import ScalarPlusNuclear.Current
import ScalarPlusNuclear.Proofs.CompactSquare

noncomputable section

namespace ScalarPlusNuclear.Proofs

open Current

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private theorem pointDerivation_apply_one
    {χ : Operators 𝕜 X →ₐ[𝕜] 𝕜} {D : Operators 𝕜 X →ₗ[𝕜] 𝕜}
    (hD : IsPointDerivation χ D) : D 1 = 0 := by
  have h := hD 1 1
  simp only [mul_one, map_one, one_mul] at h
  linear_combination -h

private theorem scalarCharacter_eq_zero_iff_nuclear
    {χ : Operators 𝕜 X →ₐ[𝕜] 𝕜} (hχ : IsScalarCharacter χ) (T : Operators 𝕜 X) :
    χ T = 0 ↔ IsNuclear T := by
  simpa only [zero_smul, sub_zero, eq_comm] using (hχ T 0).symm

private theorem mem_nuclearPower_one_iff (T : Operators 𝕜 X) :
    T ∈ NuclearPower 𝕜 X 1 ↔ IsNuclear T := by
  let N : Submodule 𝕜 (Operators 𝕜 X) := {
    carrier := {T | IsNuclear T}
    zero_mem' := ⟨fun _ => 0, fun _ => 0, by simp, by simp⟩
    add_mem' := isNuclear_add
    smul_mem' := fun a _ h => isNuclear_smul a h }
  constructor
  · intro h
    have hle : NuclearPower 𝕜 X 1 ≤ N := by
      apply Submodule.span_le.mpr
      rintro U ⟨L, hL, hmem, rfl⟩
      cases L with
      | nil => simp at hL
      | cons V tail =>
        have ht : tail = [] := by simpa using hL
        subst tail
        change IsNuclear ([V].prod)
        simpa using hmem V (by simp)
    exact hle h
  · intro hT
    exact Submodule.subset_span ⟨[T], rfl, by simpa, by simp⟩

private theorem nuclear_mul_mem_power_two (A B : NuclearPower 𝕜 X 1) :
    (A : Operators 𝕜 X) * (B : Operators 𝕜 X) ∈ NuclearPower 𝕜 X 2 := by
  refine Submodule.subset_span ⟨[A.val, B.val], rfl, ?_, by simp⟩
  intro U hU
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hU
  rcases hU with rfl | rfl
  · exact (mem_nuclearPower_one_iff _).mp A.property
  · exact (mem_nuclearPower_one_iff _).mp B.property

private theorem nuclearPower_two_le_ker_pointDerivation
    {χ : Operators 𝕜 X →ₐ[𝕜] 𝕜} (hχ : IsScalarCharacter χ)
    {D : Operators 𝕜 X →ₗ[𝕜] 𝕜} (hD : IsPointDerivation χ D) :
    NuclearPower 𝕜 X 2 ≤ LinearMap.ker D := by
  apply Submodule.span_le.mpr
  rintro T ⟨L, hlen, hall, rfl⟩
  obtain ⟨A, B, rfl⟩ : ∃ A B, L = [A, B] := by
    match L with
    | [] | [_] | _ :: _ :: _ :: _ => simp at hlen
    | [A, B] => exact ⟨A, B, rfl⟩
  have ha := (scalarCharacter_eq_zero_iff_nuclear hχ A).mpr (hall A (by simp))
  have hb := (scalarCharacter_eq_zero_iff_nuclear hχ B).mpr (hall B (by simp))
  simp [LinearMap.mem_ker, hD A B, ha, hb]

private def nuclearRemainder (χ : Operators 𝕜 X →ₐ[𝕜] 𝕜) (hχ : IsScalarCharacter χ) :
    Operators 𝕜 X →ₗ[𝕜] NuclearPower 𝕜 X 1 :=
  (LinearMap.id - χ.toLinearMap.smulRight 1).codRestrict _ fun T =>
    (mem_nuclearPower_one_iff _).mpr ((hχ T (χ T)).mpr rfl)

private theorem nuclearRemainder_val
    (χ : Operators 𝕜 X →ₐ[𝕜] 𝕜) (hχ : IsScalarCharacter χ) (T : Operators 𝕜 X) :
    (nuclearRemainder χ hχ T : Operators 𝕜 X) = T - χ T • 1 := rfl

private theorem nuclearRemainder_scalar_add
    (χ : Operators 𝕜 X →ₐ[𝕜] 𝕜) (hχ : IsScalarCharacter χ) (a : 𝕜) (S : NuclearPower 𝕜 X 1) :
    nuclearRemainder χ hχ (a • (1 : Operators 𝕜 X) + S.val) = S := by
  have hχS : χ S.val = 0 :=
    (scalarCharacter_eq_zero_iff_nuclear hχ S.val).mpr ((mem_nuclearPower_one_iff _).mp S.property)
  apply Subtype.ext
  rw [nuclearRemainder_val, map_add, map_smul, map_one, smul_eq_mul, mul_one, hχS, add_zero]
  abel

private def derivationFromFirstQuotient
    (χ : Operators 𝕜 X →ₐ[𝕜] 𝕜) (hχ : IsScalarCharacter χ)
    (f : FirstQuotient 𝕜 X →ₗ[𝕜] 𝕜) : Operators 𝕜 X →ₗ[𝕜] 𝕜 :=
  (f.comp ((NuclearPower 𝕜 X 2).comap (NuclearPower 𝕜 X 1).subtype).mkQ).comp
    (nuclearRemainder χ hχ)

private theorem derivationFromFirstQuotient_formula
    (χ : Operators 𝕜 X →ₐ[𝕜] 𝕜) (hχ : IsScalarCharacter χ)
    (f : FirstQuotient 𝕜 X →ₗ[𝕜] 𝕜) :
    DerivationFormula (derivationFromFirstQuotient χ hχ f) f := by
  intro a S
  change f (Submodule.Quotient.mk (nuclearRemainder χ hχ (a • 1 + S.val))) = _
  rw [nuclearRemainder_scalar_add]

private theorem derivationFromFirstQuotient_isPointDerivation
    (χ : Operators 𝕜 X →ₐ[𝕜] 𝕜) (hχ : IsScalarCharacter χ)
    (f : FirstQuotient 𝕜 X →ₗ[𝕜] 𝕜) :
    IsPointDerivation χ (derivationFromFirstQuotient χ hχ f) := by
  intro A B
  let p := nuclearRemainder χ hχ
  let J := (NuclearPower 𝕜 X 2).comap (NuclearPower 𝕜 X 1).subtype
  let R : Operators 𝕜 X := (p A : Operators 𝕜 X) * (p B : Operators 𝕜 X)
  have hR : R ∈ NuclearPower 𝕜 X 2 := nuclear_mul_mem_power_two (p A) (p B)
  have hχp (T : Operators 𝕜 X) : χ (p T).val = 0 :=
    (scalarCharacter_eq_zero_iff_nuclear hχ _).mpr
      ((mem_nuclearPower_one_iff _).mp (p T).property)
  have hχR : χ R = 0 := by simp [R, hχp]
  let R' : NuclearPower 𝕜 X 1 := ⟨R, (mem_nuclearPower_one_iff _).mpr
    ((scalarCharacter_eq_zero_iff_nuclear hχ _).mp hχR)⟩
  have hRm : J.mkQ R' = 0 := (Submodule.Quotient.mk_eq_zero J).mpr hR
  have hDecomp : p (A * B) = R' + χ A • p B + χ B • p A := by
    apply Subtype.ext
    change (p (A * B) : Operators 𝕜 X) = R + χ A • (p B : Operators 𝕜 X) + χ B • (p A : Operators 𝕜 X)
    rw [show R = (p A : Operators 𝕜 X) * (p B : Operators 𝕜 X) from rfl]
    simp only [p, nuclearRemainder_val, map_mul]
    rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, smul_mul_assoc, one_mul,
      smul_sub, smul_sub]
    simp only [smul_smul, one_mul]
    rw [mul_comm (χ B) (χ A)]
    abel
  change f (J.mkQ (p (A * B))) = χ A * f (J.mkQ (p B)) + f (J.mkQ (p A)) * χ B
  simp only [hDecomp, map_add, map_smul, hRm, zero_add, smul_eq_mul, mul_comm (χ B)]

private theorem eq_derivationFromFirstQuotient_of_formula
    (χ : Operators 𝕜 X →ₐ[𝕜] 𝕜) (hχ : IsScalarCharacter χ)
    {D : Operators 𝕜 X →ₗ[𝕜] 𝕜} {f : FirstQuotient 𝕜 X →ₗ[𝕜] 𝕜}
    (h : DerivationFormula D f) : D = derivationFromFirstQuotient χ hχ f := by
  ext T
  have hd := h (χ T) (nuclearRemainder χ hχ T)
  rw [nuclearRemainder_val] at hd
  change D (χ T • (1 : Operators 𝕜 X) + (T - χ T • 1)) = _ at hd
  rw [show χ T • (1 : Operators 𝕜 X) + (T - χ T • 1) = T by abel] at hd
  exact hd

theorem currentPointDerivationCorrespondence : Current.PointDerivationCorrespondence 𝕜 := by
  intro X _ _ _ _ χ hχ
  constructor
  · intro D
    constructor
    · intro hD
      let N := NuclearPower 𝕜 X 1
      let J := (NuclearPower 𝕜 X 2).comap N.subtype
      let D' := D.comp N.subtype
      have hJ : J ≤ LinearMap.ker D' :=
        fun _ h => nuclearPower_two_le_ker_pointDerivation hχ hD h
      let f := J.liftQ D' hJ
      have hf : DerivationFormula D f := by
        intro a S
        change D (a • 1 + S.val) = f (J.mkQ S)
        rw [map_add, map_smul, pointDerivation_apply_one hD, smul_zero, zero_add]
        exact (Submodule.liftQ_apply J D' S).symm
      refine ⟨f, hf, fun g hg => ?_⟩
      apply LinearMap.ext
      intro q
      obtain ⟨S, rfl⟩ := J.mkQ_surjective q
      simpa using (hg 0 S).symm.trans (hf 0 S)
    · rintro ⟨f, hf, _⟩
      rw [eq_derivationFromFirstQuotient_of_formula χ hχ hf]
      exact derivationFromFirstQuotient_isPointDerivation χ hχ f
  · intro f
    exact ⟨derivationFromFirstQuotient χ hχ f,
      ⟨derivationFromFirstQuotient_isPointDerivation χ hχ f,
        derivationFromFirstQuotient_formula χ hχ f⟩,
      fun _ h => eq_derivationFromFirstQuotient_of_formula χ hχ h.2⟩

theorem currentCorollary56 : Current.Corollary56 𝕜 := by
  intro X _ _ _ hX
  obtain ⟨χ, hχ, ⟨D, hD, hDisc⟩, hZero⟩ := corollary94 X hX.2
  refine ⟨χ, hχ, ⟨D, hD, ?_⟩, fun D' hD' hne hc => hne (hZero D' hD' hc)⟩
  intro h
  exact hDisc (h ▸ continuous_const)

private theorem ker_representation_nontrivial [CompleteSpace X]
    (hX : ¬ FiniteDimensional 𝕜 X) {n : ℕ}
    (Φ : Operators 𝕜 X →ₐ[𝕜] Matrix (Fin n) (Fin n) 𝕜) :
    LinearMap.ker Φ.toLinearMap ≠ ⊥ := by
  have : Nontrivial X := by
    by_contra! h
    exact hX inferInstance
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  obtain ⟨f, hf⟩ := exists_apply_eq_one (𝕜 := 𝕜) hx
  let l : X →ₗ[𝕜] Operators 𝕜 X := {
    toFun y := f.smulRight y
    map_add' y z := by ext t; simp [smul_add]
    map_smul' c y := by ext t; simp [smul_comm (f t) c] }
  have hl : Function.Injective l := by
    intro y z h
    simpa [l, hf] using DFunLike.congr_fun h x
  intro hbot
  exact hX (FiniteDimensional.of_injective (Φ.toLinearMap.comp l)
    ((LinearMap.ker_eq_bot.mp hbot).comp hl))

private theorem continuous_representation_apply [CompleteSpace X]
    (hX : SectionNineHypotheses 𝕜 X)
    {χ : Operators 𝕜 X →ₐ[𝕜] 𝕜} (hχ : IsScalarCharacter χ)
    {n : ℕ} (hn : 0 < n) (Φ : Operators 𝕜 X →ₐ[𝕜] Matrix (Fin n) (Fin n) 𝕜)
    (hΦ : Continuous Φ) (T : Operators 𝕜 X) : Φ T = χ T • 1 := by
  let : NeZero n := ⟨hn.ne'⟩
  let K := LinearMap.ker Φ.toLinearMap
  have hmem (A : Operators 𝕜 X) : A ∈ K ↔ Φ A = 0 := LinearMap.mem_ker
  have hK : NontrivialClosedIdeal K := by
    refine ⟨ker_representation_nontrivial hX.1 Φ, ?_, isClosed_singleton.preimage hΦ, ?_⟩
    · intro h
      have h₁ : (1 : Operators 𝕜 X) ∈ K := h ▸ Submodule.mem_top
      have h : (1 : Matrix (Fin n) (Fin n) 𝕜) = 0 := by
        simpa only [map_one] using (hmem 1).mp h₁
      exact one_ne_zero h
    · intro A B hB
      have h := (hmem B).mp hB
      exact ⟨(hmem _).mpr (by rw [map_mul, h, mul_zero]),
        (hmem _).mpr (by rw [map_mul, h, zero_mul])⟩
  obtain ⟨I, _, hI, hUnique⟩ := compactIsUniqueIdeal_of_sectionNine hX
  have hS : T - χ T • (1 : Operators 𝕜 X) ∈ K := by
    rw [hUnique K hK]
    exact (hI _).mpr (isNuclear_isCompactOperator ((hχ T (χ T)).mpr rfl))
  exact sub_eq_zero.mp (by simpa only [map_sub, map_smul, map_one] using (hmem _).mp hS)

private def derivationMatrix (a b : 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  fun i j => if i = j then a else if i = 0 then b else 0

private def derivationMatrixHom (χ : Operators 𝕜 X →ₐ[𝕜] 𝕜)
    (D : Operators 𝕜 X →ₗ[𝕜] 𝕜) (hD : IsPointDerivation χ D) :
    Operators 𝕜 X →ₐ[𝕜] Matrix (Fin 2) (Fin 2) 𝕜 where
  toFun T := derivationMatrix (χ T) (D T)
  map_zero' := by ext i j; simp [derivationMatrix]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [derivationMatrix, pointDerivation_apply_one hD]
  map_add' A B := by ext i j; fin_cases i <;> fin_cases j <;> simp [derivationMatrix]
  map_mul' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [derivationMatrix, Matrix.mul_apply, Fin.sum_univ_two, hD A B]
  commutes' a := by
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one,
      pointDerivation_apply_one hD, smul_eq_mul, mul_one, mul_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [derivationMatrix]

theorem currentCorollary57 : Current.Corollary57 𝕜 := by
  intro X _ _ _ hX
  obtain ⟨χ, hχ, ⟨D, hD, hDne⟩, hDisc⟩ := currentCorollary56 X hX
  let Φ := derivationMatrixHom χ D hD
  refine ⟨χ, hχ, fun _ hn Ψ hΨ T => continuous_representation_apply hX.2 hχ hn Ψ hΨ T,
    Φ, ?_, ?_⟩
  · intro hc
    apply hDisc D hD hDne
    change Continuous fun T => Φ T 0 1
    exact ((continuous_apply 1).comp (continuous_apply 0)).comp hc
  · ext M
    constructor
    · rintro ⟨T, rfl⟩
      simp [Φ, derivationMatrixHom, derivationMatrix, DualNumberMatrices]
    · intro hM
      have hm₁ : M 1 0 = 0 := hM.1
      have hm₂ : M 0 0 = M 1 1 := hM.2
      have hnonzero : ∃ T, D T ≠ 0 := by
        by_contra! h
        exact hDne (LinearMap.ext h)
      obtain ⟨T, hT⟩ := hnonzero
      let S := (D T)⁻¹ • (T - χ T • (1 : Operators 𝕜 X))
      have hsχ : χ S = 0 := by simp [S]
      have hsD : D S = 1 := by simp [S, pointDerivation_apply_one hD, hT]
      let U := M 0 0 • (1 : Operators 𝕜 X) + M 0 1 • S
      have huχ : χ U = M 0 0 := by simp [U, hsχ]
      have huD : D U = M 0 1 := by simp [U, hsD, pointDerivation_apply_one hD]
      refine ⟨U, ?_⟩
      change derivationMatrix (χ U) (D U) = M
      rw [huχ, huD]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [derivationMatrix, hm₁, hm₂]

end ScalarPlusNuclear.Proofs
