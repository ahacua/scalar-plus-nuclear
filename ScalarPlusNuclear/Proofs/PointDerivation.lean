import ScalarPlusNuclear.Proofs.CompactPowers
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

theorem exists_discontinuous_pointDerivation_of_mem_compact_not_mem_square
    (hX : SectionNineHypotheses 𝕜 X) {T : Operators 𝕜 X} (hT : IsCompactOperator T)
    (hT' : T ∉ CompactPower 𝕜 X 2) :
    ∃ D : Operators 𝕜 X →ₗ[𝕜] 𝕜, IsPointDerivation (scalarCharacter hX) D ∧ ¬ Continuous D := by
  let K := compactEndomorphisms 𝕜 X
  let J := (CompactPower 𝕜 X 2).comap K.subtype
  let T' : K := ⟨T, hT⟩
  have hQ : J.mkQ T' ≠ 0 := fun h => hT' ((Submodule.Quotient.mk_eq_zero J).mp h)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one 𝕜 hQ
  let χ := scalarCharacter hX
  let hL : Operators 𝕜 X →ₗ[𝕜] Operators 𝕜 X := LinearMap.id - χ.toLinearMap.smulRight 1
  let p : Operators 𝕜 X →ₗ[𝕜] K := hL.codRestrict K fun A => compact_sub_compactScalar hX A
  let D := (f.comp J.mkQ).comp p
  have hp (A : Operators 𝕜 X) : (p A : Operators 𝕜 X) = A - χ A • 1 := rfl
  have hχT : χ T = 0 := ((compact_sub_scalar_iff hX T 0).1 (by simpa using hT)).symm
  have hDT : D T = 1 := by
    have hpT : p T = T' := Subtype.ext (by rw [hp, hχT, zero_smul, sub_zero])
    change f (J.mkQ (p T)) = 1
    rw [hpT, hf]
  have hD : IsPointDerivation χ D := by
    intro A B
    let R : Operators 𝕜 X := (p A : Operators 𝕜 X) * (p B : Operators 𝕜 X)
    have hR : R ∈ K := (show IsCompactOperator (p A : Operators 𝕜 X) from (p A).property).comp_clm
      (p B : Operators 𝕜 X)
    let R' : K := ⟨R, hR⟩
    have hm : R' ∈ J := by
      change R ∈ CompactPower 𝕜 X 2
      apply Submodule.subset_span
      refine ⟨[(p A : Operators 𝕜 X), (p B : Operators 𝕜 X)], rfl, ?_, by simp [R]⟩
      intro C hC
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hC
      rcases hC with rfl | rfl
      · exact (p A).property
      · exact (p B).property
    have hRm : J.mkQ R' = 0 := (Submodule.Quotient.mk_eq_zero J).mpr hm
    have hDecomp : p (A * B) = R' + χ A • p B + χ B • p A := by
      apply Subtype.ext
      change (p (A * B) : Operators 𝕜 X) = R + χ A • (p B : Operators 𝕜 X) + χ B • (p A : Operators 𝕜 X)
      rw [show R = (p A : Operators 𝕜 X) * (p B : Operators 𝕜 X) from rfl, hp, hp, hp, map_mul]
      rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, smul_mul_assoc, one_mul,
        smul_sub, smul_sub]
      simp only [smul_smul, one_mul]
      rw [mul_comm (χ B) (χ A)]
      abel
    change f (J.mkQ (p (A * B))) = χ A * f (J.mkQ (p B)) + f (J.mkQ (p A)) * χ B
    simp only [hDecomp, map_add, map_smul, hRm, zero_add, smul_eq_mul, mul_comm (χ B)]
  refine ⟨D, hD, fun hcont => ?_⟩
  have hzero := continuous_pointDerivation_eq_zero hX hD hcont
  rw [hzero, LinearMap.zero_apply] at hDT
  exact zero_ne_one hDT

theorem corollary94_of_compact_not_mem_square {𝕜 : Type} [RCLike 𝕜]
    (hw : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
      SectionNineHypotheses 𝕜 X → ∃ T : Operators 𝕜 X, IsCompactOperator T ∧ T ∉ CompactPower 𝕜 X 2) :
    ScalarPlusNuclear.Corollary94 𝕜 := by
  intro X _ _ _ hX
  obtain ⟨T, hT, hT'⟩ := hw X hX
  exact ⟨scalarCharacter hX, scalarCharacter_spec hX,
    exists_discontinuous_pointDerivation_of_mem_compact_not_mem_square hX hT hT',
    fun _ hD hcont => continuous_pointDerivation_eq_zero hX hD hcont⟩

end ScalarPlusNuclear.Proofs
