import ScalarPlusNuclear.Proofs.Blocks
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

noncomputable section

open scoped InnerProductSpace BigOperators

namespace ScalarPlusNuclear.Proofs

theorem meanPair_swap {N : ℕ} (x y : Coordinates N) :
    meanPair x y = meanPair y x := by
  simp only [meanPair, mul_comm]

theorem meanPair_add {N : ℕ} (x y z : Coordinates N) :
    meanPair (x + y) z = meanPair x z + meanPair y z := by
  simp only [meanPair, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div]

theorem coord_eq_zero_of_meanPair_eq_zero {N : ℕ} (hN : 0 < N)
    {x : Coordinates N} (hx : meanPair x x = 0) : x = 0 := by
  have hd : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hs : ∑ t, x t * x t = 0 := (div_eq_zero_iff.mp hx).resolve_right hd
  ext t
  have ht := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (x i))
    (Finset.mem_univ t)
  rw [hs] at ht
  simp only [Pi.zero_apply]
  nlinarith [mul_self_nonneg (x t)]

theorem block_orthogonal_V_R {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) {v z : Coordinates b.N} (hv : v ∈ b.V) (hz : z ∈ b.R) :
    meanPair v z = 0 := by
  obtain ⟨w, hw, h, hh, rfl⟩ := Submodule.mem_sup.mp hv
  rw [meanPair_add, hb.2.2.2.2.1 w hw z hz, hb.2.2.2.1 h hh z hz, add_zero]

theorem block_mem_V_of_orthogonal_R {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) (x : Coordinates b.N)
    (hx : ∀ z ∈ b.R, meanPair x z = 0) : x ∈ b.V := by
  have hx' : x ∈ b.V ⊔ b.R := by rw [hb.2.1]; exact Submodule.mem_top
  obtain ⟨v, hv, z, hz, rfl⟩ := Submodule.mem_sup.mp hx'
  have h := hx z hz
  rw [meanPair_add, block_orthogonal_V_R b hb hv hz, zero_add] at h
  simpa only [coord_eq_zero_of_meanPair_eq_zero b.positive h, add_zero] using hv

theorem coord_sum_single {N : ℕ} (x : Coordinates N) :
    (∑ i : Fin N, x i • (Pi.single i 1 : Coordinates N)) = x := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem meanPair_representation {N : ℕ} (hN : 0 < N)
    (g : Coordinates N →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ y, |g y| ≤ C * meanL1 y) :
    ∃ z : Coordinates N, ‖z‖ ≤ C ∧ ∀ y, g y = meanPair y z := by
  let z : Coordinates N := fun i => (N : ℝ) * g (Pi.single i 1)
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨z, (pi_norm_le_iff_of_nonneg hC).2 fun i => ?_, fun y => ?_⟩
  · have h1 : meanL1 (Pi.single i (1 : ℝ) : Coordinates N) = 1 / N := by
      rw [meanL1, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    have h := hg (Pi.single i 1)
    rw [h1] at h
    change ‖(N : ℝ) * g (Pi.single i 1)‖ ≤ C
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hN']
    calc
      _ ≤ (N : ℝ) * (C * (1 / N)) := mul_le_mul_of_nonneg_left h hN'.le
      _ = C := by field_simp
  · have h := congrArg g (coord_sum_single y)
    simp only [map_sum, map_smul, smul_eq_mul] at h
    rw [← h, meanPair]
    simp only [z, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    field_simp

theorem exists_block_adjoint_preimage {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) (hκ : 0 < κ) (x : Hilb ℝ d) :
    ∃ z : b.V, b.adjoint z.val = x ∧ ‖z‖ ≤ ‖x‖ / κ := by
  let L : b.S →ₗ[ℝ] ℝ :=
    ((innerSL ℝ x).toLinearMap.comp (blockAdjointLinear b)).comp b.S.subtype
  let C := ‖x‖ / κ
  have hC : 0 ≤ C := div_nonneg (norm_nonneg _) hκ.le
  let μ := meanL1Seminorm b.N
  let p := Seminorm.of (fun y => C * μ y)
    (fun y z => (mul_le_mul_of_nonneg_left (map_add_le_add μ y z) hC).trans_eq (mul_add _ _ _))
    (fun a y => by rw [map_smul_eq_mul]; ring)
  have hL (y : b.S) : L y ≤ p y.val := by
    have hbound : ‖b.adjoint y.val‖ ≤ meanL1 y.val / κ := by
      have H := hb.2.2.2.2.2 y.val (Or.inr y.prop)
      exact (adjoint_le_sqrt_meanPair b hb _).trans
        ((le_div_iff₀ hκ).2 (by rwa [mul_comm]))
    change ⟪x, b.adjoint y.val⟫_ℝ ≤ C * meanL1 y.val
    calc
      _ ≤ ‖x‖ * ‖b.adjoint y.val‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (meanL1 y.val / κ) := mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
      _ = _ := by unfold C; ring
  obtain ⟨g, hg, hgn⟩ := Module.Dual.exists_extension_of_le_seminorm_real b.S L hL
  obtain ⟨z, hzn, hzrepr⟩ := meanPair_representation b.positive g hC hgn
  have hgS (y : Coordinates b.N) (hy : y ∈ b.S) :
      meanPair y z = ⟪x, b.adjoint y⟫_ℝ := (hzrepr y).symm.trans (hg ⟨y,hy⟩)
  have hzV : z ∈ b.V := by
    apply block_mem_V_of_orthogonal_R b hb
    intro u hu
    have huS : u ∈ b.S := (show b.R ≤ b.S from le_sup_right) hu
    have hOrth := hb.2.2.2.1 (b.I (b.adjoint u)) (LinearMap.mem_range_self _ _) u hu
    have hzero : b.adjoint u = 0 := by
      rw [← inner_adjoint, real_inner_self_eq_norm_sq] at hOrth
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hOrth)
    rw [meanPair_swap, hgS u huS, hzero, inner_zero_right]
  refine ⟨⟨z,hzV⟩, ?_, hzn⟩
  have hh (h : Hilb ℝ d) : ⟪h, b.adjoint z⟫_ℝ = ⟪h, x⟫_ℝ := by
    have hH : b.I h ∈ b.S := (show b.H ≤ b.S from le_sup_left)
      (LinearMap.mem_range_self _ _)
    rw [inner_adjoint, hgS (b.I h) hH, block_adjoint_is_leftInverse b hb, real_inner_comm]
  apply ext_inner_left ℝ
  exact hh

theorem hilbert_block_lift {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) (hκ : 0 < κ) {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (F : H →L[ℝ] Hilb ℝ d) (hF : CoordinateBound F) :
    ∃ Z : H →L[ℝ] b.V, (∀ x, b.adjoint (Z x).val = F x) ∧ ‖Z‖ ≤ κ⁻¹ := by
  let e := stdOrthonormalBasis ℝ H
  choose z hzadj hzn using fun i => exists_block_adjoint_preimage b hb hκ (F (e i))
  let G := e.toBasis.constr ℝ z
  have hGe (i : Fin (Module.finrank ℝ H)) : G (e i) = z i :=
    e.toBasis.constr_basis ℝ z i
  have hformula (x : H) : G x = ∑ i, e.repr x i • z i := by
    have h := congrArg G (e.sum_repr x)
    simpa only [map_sum, map_smul, hGe] using h.symm
  have hFsum : (∑ i, ‖F (e i)‖ ^ 2) ≤ 1 := by
    have hnorm (x : Hilb ℝ d) : ‖x‖ ^ 2 = ∑ a, x a ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x
    simp only [hnorm]
    rw [Finset.sum_comm]
    have hn (a : Fin d) : (∑ i, F (e i) a ^ 2) = ‖(EuclideanSpace.proj a).comp F‖ ^ 2 :=
      (e.norm_dual ((EuclideanSpace.proj a).comp F)).symm
    simpa only [CoordinateBound, hn] using hF
  have hzsum : (∑ i, ‖z i‖ ^ 2) ≤ κ⁻¹ ^ 2 := by
    calc
      (∑ i, ‖z i‖ ^ 2) ≤ ∑ i, (‖F (e i)‖ / κ) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hzn i) 2
      _ ≤ κ⁻¹ ^ 2 := by
        simp only [div_pow, ← Finset.sum_div, inv_pow]
        exact (div_le_div_of_nonneg_right hFsum (sq_nonneg _)).trans_eq (one_div _)
  have hnorm (x : H) : ‖G x‖ ≤ κ⁻¹ * ‖x‖ := by
    rw [hformula]
    have hs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun i => |e.repr x i|) (fun i => ‖z i‖)
    have hfirst : Real.sqrt (∑ i, |e.repr x i| ^ 2) = ‖x‖ := by
      rw [← e.repr.norm_map x, EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs]
    have hsecond := Real.sqrt_le_sqrt hzsum
    rw [Real.sqrt_sq (inv_nonneg.mpr hκ.le)] at hsecond
    calc
      ‖∑ i, e.repr x i • z i‖ ≤ ∑ i, |e.repr x i| * ‖z i‖ := by
        simpa only [norm_smul, Real.norm_eq_abs] using
          norm_sum_le Finset.univ (fun i => e.repr x i • z i)
      _ ≤ ‖x‖ * κ⁻¹ := by
        rw [hfirst] at hs
        exact hs.trans (mul_le_mul_of_nonneg_left hsecond (norm_nonneg x))
      _ = _ := mul_comm _ _
  let Z := G.mkContinuous κ⁻¹ hnorm
  refine ⟨Z, ?_, G.mkContinuous_norm_le (inv_nonneg.mpr hκ.le) hnorm⟩
  have hcomp : (blockAdjointLinear b).comp (b.V.subtype.comp G) = F.toLinearMap := by
    apply e.toBasis.ext
    intro i
    change b.adjoint (G (e i)).val = _
    rw [hGe, hzadj]
    rfl
  exact fun x => LinearMap.congr_fun hcomp x

theorem coordinateBound_comp_contraction {d : ℕ} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : F →L[ℝ] Hilb ℝ d} (hG : CoordinateBound G) {J : E →L[ℝ] F} (hJ : ‖J‖ ≤ 1) :
    CoordinateBound (G.comp J) := by
  refine (Finset.sum_le_sum fun a _ => ?_).trans hG
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← ContinuousLinearMap.comp_assoc]
  exact (((EuclideanSpace.proj a).comp G).opNorm_comp_le J).trans
    (mul_le_of_le_one_right (norm_nonneg _) hJ)

section SplitSum

variable {P Q H V : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A bounded operator obtained by prescribing maps on the two summands of an ℓ₁ sum. -/
theorem assemble_hilbert_sum (i : P →L[ℝ] Q) (j : H →L[ℝ] Q)
    (hnorm : ∀ x h, ‖i x + j h‖ = ‖x‖ + ‖h‖)
    (hsurj : ∀ q, ∃ x h, i x + j h = q)
    (A : P →L[ℝ] V) (Z : H →L[ℝ] V) {B : ℝ} (hA : ‖A‖ ≤ B) (hZ : ‖Z‖ ≤ B) :
    ∃ W : Q →L[ℝ] V, ‖W‖ ≤ B ∧ ∀ x h, W (i x + j h) = A x + Z h := by
  let C := i.toLinearMap.coprod j.toLinearMap
  have hC (x : P) (h : H) : C (x,h) = i x + j h := rfl
  have hinj : Function.Injective C := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    rintro ⟨x,h⟩ hmem
    have hz : i x + j h = 0 := LinearMap.mem_ker.mp hmem
    have hsum := hnorm x h
    rw [hz, norm_zero] at hsum
    change (x,h) ∈ (⊥ : Submodule ℝ (P × H))
    have hx : x = 0 := norm_le_zero_iff.mp
      ((le_add_of_nonneg_right (norm_nonneg h)).trans_eq hsum.symm)
    have hh : h = 0 := norm_le_zero_iff.mp
      ((le_add_of_nonneg_left (norm_nonneg x)).trans_eq hsum.symm)
    simp [hx, hh]
  have hs : Function.Surjective C := by
    intro q
    obtain ⟨x,h,heq⟩ := hsurj q
    exact ⟨(x,h), heq⟩
  let e := LinearEquiv.ofBijective C ⟨hinj,hs⟩
  let W := (A.toLinearMap.coprod Z.toLinearMap).comp e.symm.toLinearMap
  have hW x h : W (i x + j h) = A x + Z h := by
    rw [← hC x h]
    change (A.toLinearMap.coprod Z.toLinearMap) (e.symm (e (x,h))) = _
    rw [e.symm_apply_apply]
    rfl
  have hB : 0 ≤ B := (norm_nonneg _).trans hA
  have hbound q : ‖W q‖ ≤ B * ‖q‖ := by
    obtain ⟨x,h,rfl⟩ := hsurj q
    rw [hW, hnorm, mul_add]
    exact (norm_add_le _ _).trans
      (add_le_add (A.le_of_opNorm_le hA x) (Z.le_of_opNorm_le hZ h))
  exact ⟨W.mkContinuous B hbound, W.mkContinuous_norm_le hB hbound, hW⟩

end SplitSum

section ChainLift

variable {d : ℕ} {b : ACBlock d} {κ : ℝ} {P Q H : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
private theorem lift_on_sum_of_components
    (i : P →L[ℝ] Q) (j : H →L[ℝ] Q) (hnorm : ∀ x h, ‖i x + j h‖ = ‖x‖ + ‖h‖)
    (hsurj : ∀ q, ∃ x h, i x + j h = q)
    (F : Q →L[ℝ] Hilb ℝ d) (A : P →L[ℝ] b.V) (Z : H →L[ℝ] b.V)
    (hA : ∀ x, b.adjoint (A x).val = F (i x))
    (hZ : ∀ h, b.adjoint (Z h).val = F (j h))
    {B : ℝ} (hAnorm : ‖A‖ ≤ B) (hZnorm : ‖Z‖ ≤ B) :
    ∃ W : Q →L[ℝ] b.V, ‖W‖ ≤ B ∧
      (∀ q, b.adjoint (W q).val = F q) ∧ ∀ x h, W (i x + j h) = A x + Z h := by
  obtain ⟨W, hWnorm, hW⟩ := assemble_hilbert_sum i j hnorm hsurj A Z hAnorm hZnorm
  refine ⟨W, hWnorm, ?_, hW⟩
  intro q
  obtain ⟨x,h,rfl⟩ := hsurj q
  rw [hW, map_add]
  change blockAdjointLinear b ((A x).val + (Z h).val) = _
  rw [map_add]
  exact congrArg₂ (· + ·) (hA x) (hZ h)

theorem extend_hilbert_sum_lift (hb : b.admissible κ) (hκ : 0 < κ)
    (i : P →L[ℝ] Q) (j : H →L[ℝ] Q) (hnorm : ∀ x h, ‖i x + j h‖ = ‖x‖ + ‖h‖)
    (hsurj : ∀ q, ∃ x h, i x + j h = q)
    (F : Q →L[ℝ] Hilb ℝ d) (hF : CoordinateBound F) (A : P →L[ℝ] b.V)
    (hA : ∀ x, b.adjoint (A x).val = F (i x))
    {B : ℝ} (hAnorm : ‖A‖ ≤ B) (hB : κ⁻¹ ≤ B) :
    ∃ W : Q →L[ℝ] b.V, ‖W‖ ≤ B ∧
      (∀ q, b.adjoint (W q).val = F q) ∧ ∀ x, W (i x) = A x := by
  have hJ : ‖j‖ ≤ 1 := j.opNorm_le_bound zero_le_one fun h => by
    simpa using (hnorm 0 h).le
  obtain ⟨Z, hZ, hZnorm⟩ := hilbert_block_lift b hb hκ (F.comp j)
    (coordinateBound_comp_contraction hF hJ)
  obtain ⟨W, hW, hWadj, heq⟩ := lift_on_sum_of_components i j hnorm hsurj F A Z hA hZ
    hAnorm (hZnorm.trans hB)
  exact ⟨W, hW, hWadj, fun x => by simpa using heq x 0⟩

/-- The lift on a Hilbert addition can be chosen to vanish on one prescribed graph. -/
theorem extend_graph_hilbert_sum_lift (hb : b.admissible κ) (hκ : 0 < κ)
    (i : P →L[ℝ] Q) (j : H →L[ℝ] Q) (hnorm : ∀ x h, ‖i x + j h‖ = ‖x‖ + ‖h‖)
    (hsurj : ∀ q, ∃ x h, i x + j h = q)
    (F : Q →L[ℝ] Hilb ℝ d) (hF : CoordinateBound F) (A : P →L[ℝ] b.V)
    (hA : ∀ x, b.adjoint (A x).val = F (i x))
    (L : Hilb ℝ d →L[ℝ] P) (hL : ‖L‖ ≤ 1)
    (U : Hilb ℝ d →L[ℝ] H) (hU : ∀ h, ‖U h‖ = ‖h‖)
    (hkill : ∀ h, F (i (L h) + j (U h)) = 0)
    {B : ℝ} (hAnorm : ‖A‖ ≤ B) :
    ∃ W : Q →L[ℝ] b.V, ‖W‖ ≤ B + κ⁻¹ ∧
      (∀ q, b.adjoint (W q).val = F q) ∧
      (∀ x, W (i x) = A x) ∧ ∀ h, W (i (L h) + j (U h)) = 0 := by
  have hJ : ‖j‖ ≤ 1 := j.opNorm_le_bound zero_le_one fun h => by
    simpa using (hnorm 0 h).le
  have hinj : Function.Injective U := ((AddMonoidHomClass.isometry_iff_norm U).mpr hU).injective
  let R := LinearMap.range U.toLinearMap
  let O := Rᗮ
  let e := LinearEquiv.ofInjective U.toLinearMap hinj
  have he (x : R) : U (e.symm x) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  have henorm (x : R) : ‖e.symm x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul, ← hU, he]
    rfl
  let π := (e.symm.toLinearMap.mkContinuous 1 henorm).comp R.orthogonalProjectionOnto
  let πo := O.orthogonalProjectionOnto
  have hπ (h : H) : U (π h) = R.starProjection h := he (R.orthogonalProjectionOnto h)
  have hπnorm : ‖π‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      R.orthogonalProjectionOnto_norm_le (norm_nonneg R.orthogonalProjectionOnto) zero_le_one).trans_eq (one_mul _)
  have hπ_left (h : Hilb ℝ d) : π (U h) = h := by
    apply hinj
    rw [hπ]
    exact R.starProjection_eq_self_iff.mpr ⟨h,rfl⟩
  have hπo_zero (h : Hilb ℝ d) : πo (U h) = 0 :=
    R.orthogonalProjectionOnto_orthogonal_apply_eq_zero ⟨h,rfl⟩
  have hdecomp (h : H) : U (π h) + (πo h).val = h := by
    rw [hπ]
    exact R.starProjection_add_starProjection_orthogonal h
  have hsub : ‖O.subtypeL‖ ≤ 1 := O.subtypeL.opNorm_le_bound zero_le_one (fun _ => by simp)
  obtain ⟨Z, hZ, hZnorm⟩ := hilbert_block_lift b hb hκ ((F.comp j).comp O.subtypeL)
    (coordinateBound_comp_contraction (coordinateBound_comp_contraction hF hJ) hsub)
  let W₀ := -(A.comp (L.comp π)) + Z.comp πo
  have hW₀ (h : H) : b.adjoint (W₀ h).val = F (j h) := by
    change ((blockAdjointLinear b).comp b.V.subtype) (-(A (L (π h))) + Z (πo h)) = _
    rw [map_add, map_neg]
    change -b.adjoint (A (L (π h))).val + b.adjoint (Z (πo h)).val = _
    rw [hA, hZ]
    have ht := hkill (π h)
    rw [map_add] at ht
    change -F (i (L (π h))) + F (j (πo h).val) = _
    rw [← eq_neg_of_add_eq_zero_right ht, ← map_add, ← map_add, hdecomp]
  have hW₀norm : ‖W₀‖ ≤ B + κ⁻¹ := by
    have hh : ‖L.comp π‖ ≤ 1 :=
      (L.opNorm_comp_le π).trans
        ((mul_le_mul hL hπnorm (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    unfold W₀
    refine (norm_add_le (-(A.comp (L.comp π))) (Z.comp πo)).trans ?_
    rw [norm_neg (A.comp (L.comp π))]
    exact add_le_add (((A.opNorm_comp_le (L.comp π)).trans
      (mul_le_of_le_one_right (norm_nonneg _) hh)).trans hAnorm)
      (((Z.opNorm_comp_le πo).trans
        (mul_le_of_le_one_right (norm_nonneg _) O.orthogonalProjectionOnto_norm_le)).trans hZnorm)
  obtain ⟨W, hW, hWadj, heq⟩ := lift_on_sum_of_components i j hnorm hsurj F A W₀ hA hW₀
    (hAnorm.trans (le_add_of_nonneg_right (inv_nonneg.mpr hκ.le))) hW₀norm
  refine ⟨W, hW, hWadj, fun x => by simpa using heq x 0, fun h => ?_⟩
  rw [heq]
  change A (L h) + (-A (L (π (U h))) + Z (πo (U h))) = 0
  simp only [hπ_left, hπo_zero, map_zero, add_zero, add_neg_cancel]
end ChainLift

end ScalarPlusNuclear.Proofs