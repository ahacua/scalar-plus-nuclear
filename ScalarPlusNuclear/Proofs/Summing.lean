import ScalarPlusNuclear.Construction
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section

namespace ScalarPlusNuclear.Proofs

private theorem norm_unitVec_real {d : ℕ} (i : Fin d) :
    ‖unitVec ℝ i‖ = 1 := by
  simp [unitVec, EuclideanSpace.single]

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r : ACRun}

private def stageIsometry (c : Construction r Y) {n : ℕ} (hn : 0 < n) :
    Hilb ℝ (2 * n) →ₗᵢ[ℝ] Y where
  toLinearMap := (c.J n).toLinearMap
  norm_map' x := by
    simpa using c.hilbertSum n hn 0 (c.E n).zero_mem x

private def finiteHilbertEmbedding {d e : ℕ} (h : d ≤ e) :
    Hilb ℝ d →ₗᵢ[ℝ] Hilb ℝ e :=
  LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb h)

private theorem scalar_eq_zero_of_finiteHilbert_factorization (c : Construction r Y)
    {m : ℕ} (Q : Y →L[ℝ] Hilb ℝ m) (J : Hilb ℝ m →L[ℝ] Y) {a C : ℝ}
    (hs : PiTwoBound (J.comp Q - a • ContinuousLinearMap.id ℝ Y) C) : a = 0 := by
  by_contra ha
  have ha' : 0 < ‖a‖ ^ 2 := pow_pos (norm_pos_iff.mpr ha) _
  obtain ⟨k, hk⟩ := exists_nat_gt (C ^ 2 / ‖a‖ ^ 2)
  let n := k + m + 1
  have hn : 0 < n := by dsimp [n]; omega
  let Qn := (Q.comp (c.J n)).toLinearMap
  let S := LinearMap.ker Qn
  have hd : k ≤ Module.finrank ℝ S := by
    have h₁ : Module.finrank ℝ (LinearMap.range Qn) + Module.finrank ℝ S = 2 * n := by
      simpa only [finrank_euclideanSpace_fin] using Qn.finrank_range_add_finrank_ker
    have h₂ : Module.finrank ℝ (LinearMap.range Qn) ≤ m := by
      simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_le (LinearMap.range Qn)
    have hn' : n = k + m + 1 := rfl
    omega
  let W₀ := (stdOrthonormalBasis ℝ S).repr.symm.toLinearIsometry.comp (finiteHilbertEmbedding hd)
  let W := (stageIsometry c hn).comp (S.subtypeₗᵢ.comp W₀)
  have hW (x : Hilb ℝ k) : Q (W x) = 0 :=
    (W₀ x).property
  have htest := hs.2 k W.toContinuousLinearMap W.norm_toContinuousLinearMap_le
  have hterm (i : Fin k) :
      ‖(J.comp Q - a • ContinuousLinearMap.id ℝ Y) (W.toContinuousLinearMap (unitVec ℝ i))‖ =
        ‖a‖ := by
    change ‖J (Q (W (unitVec ℝ i))) - a • W (unitVec ℝ i)‖ = ‖a‖
    rw [hW, map_zero, zero_sub, norm_neg, norm_smul, W.norm_map, norm_unitVec_real, mul_one]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htest
  have hle := (Real.sqrt_le_iff).mp htest
  linarith [(div_lt_iff₀ ha').mp hk, hle.2]

private theorem piTwoBound_into_finiteHilbert [CompleteSpace Y] (h62 : Proposition62)
    (c : Construction r Y) (m : ℕ) (Q : Y →L[ℝ] Hilb ℝ m) :
    PiTwoBound Q (90 * c.K * ‖Q‖) := by
  let J := (stageIsometry c (n := m + 1) (by omega)).comp
    (finiteHilbertEmbedding (d := m) (e := 2 * (m + 1)) (by omega))
  obtain ⟨a, ha⟩ := h62 r Y c (J.toContinuousLinearMap.comp Q)
  have ha₀ := scalar_eq_zero_of_finiteHilbert_factorization c Q J.toContinuousLinearMap ha
  rw [ha₀, zero_smul, sub_zero, J.norm_toContinuousLinearMap_comp] at ha
  refine ⟨ha.1, fun d L hL => ?_⟩
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    J.norm_map] using ha.2 d L hL

private def evaluations {m : ℕ} (F : Hilb ℝ m →L[ℝ] Dual ℝ Y) :
    Y →L[ℝ] Hilb ℝ m :=
  ∑ i : Fin m, (F (unitVec ℝ i)).smulRight (unitVec ℝ i)

private theorem evaluations_apply {m : ℕ} (F : Hilb ℝ m →L[ℝ] Dual ℝ Y) (y : Y)
    (i : Fin m) : (evaluations F y) i = F (unitVec ℝ i) y := by
  classical
  simp [evaluations, unitVec, EuclideanSpace.single, Pi.single_apply, mul_ite]

private theorem norm_evaluations_le {m : ℕ} (F : Hilb ℝ m →L[ℝ] Dual ℝ Y) (hF : ‖F‖ ≤ 1) :
    ‖evaluations F‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  let L := (ContinuousLinearMap.apply ℝ ℝ y).comp F
  have heval : ‖(ContinuousLinearMap.apply ℝ ℝ y : Dual ℝ Y →L[ℝ] ℝ)‖ ≤ ‖y‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => by
      simpa [mul_comm] using f.le_opNorm y
  have hL : ‖L‖ ≤ ‖y‖ := calc
    _ ≤ ‖(ContinuousLinearMap.apply ℝ ℝ y : Dual ℝ Y →L[ℝ] ℝ)‖ * ‖F‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖y‖ * 1 := mul_le_mul heval hF (norm_nonneg F) (norm_nonneg y)
    _ = ‖y‖ := mul_one _
  have hsq : ‖evaluations F y‖ ^ 2 = ‖L‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, (EuclideanSpace.basisFun (Fin m) ℝ).norm_dual L]
    simp only [evaluations_apply, EuclideanSpace.basisFun_apply, unitVec,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, L]
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hsq]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hL

private theorem hilbert_dual_sum {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} (g : Fin m → Dual ℝ H) :
    ∃ (d : ℕ) (W : Hilb ℝ d →ₗᵢ[ℝ] H),
      ∑ i, ‖g i‖ ^ 2 = ∑ j : Fin d, ∑ i, (g i (W (unitVec ℝ j))) ^ 2 := by
  let v (i : Fin m) := (InnerProductSpace.toDual ℝ H).symm (g i)
  let S := Submodule.span ℝ (Set.range v)
  let : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  let b := stdOrthonormalBasis ℝ S
  let W := S.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  have hb (j : Fin (Module.finrank ℝ S)) : W (unitVec ℝ j) = (b j : H) := by
    change (b.repr.symm (unitVec ℝ j) : H) = _
    rw [unitVec, b.repr_symm_single]
  refine ⟨Module.finrank ℝ S, W, ?_⟩
  rw [Finset.sum_comm]
  congr 1
  funext i
  let vS : S := ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hv : ‖g i‖ = ‖vS‖ := ((InnerProductSpace.toDual ℝ H).symm.norm_map _).symm
  rw [hv, ← b.sum_sq_inner_left vS]
  congr 1
  funext j
  rw [hb, ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H)]
  rfl

/-- Proposition 6.2 implies the two estimates of Lemma 7.2. -/
theorem lemma72_of_proposition62 (h62 : ScalarPlusNuclear.Proposition62) :
    ScalarPlusNuclear.Lemma72 := by
  intro r Y _ _ _ c
  have hQ := piTwoBound_into_finiteHilbert h62 c
  refine ⟨hQ, ?_⟩
  intro H _ _ _ V
  have hK : 0 ≤ c.K := by
    unfold Construction.K ACRun.B
    have hM := r.M_ge
    have hκ := r.κ_pos
    have hη := c.η_pos
    positivity
  refine ⟨by positivity, ?_⟩
  intro m F hF
  let Q := evaluations F
  have hQn : ‖Q‖ ≤ 1 := norm_evaluations_le F hF
  obtain ⟨d, W, hsum⟩ :=
    hilbert_dual_sum fun i : Fin m => (realAdjoint V) (F (unitVec ℝ i))
  rw [hsum]
  have hsum' (j : Fin d) :
      (∑ i : Fin m, ((realAdjoint V) (F (unitVec ℝ i)) (W (unitVec ℝ j))) ^ 2) =
        ‖Q (V (W (unitVec ℝ j)))‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Q, evaluations_apply, realAdjoint, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]
  simp only [hsum']
  by_cases hV : V = 0
  · simp [hV]
  have hVnorm : 0 < ‖V‖ := norm_pos_iff.mpr hV
  let W' := (‖V‖⁻¹ : ℝ) • V.comp W.toContinuousLinearMap
  have hW' : ‖W'‖ ≤ 1 := by
    calc
      _ = ‖V‖⁻¹ * ‖V.comp W.toContinuousLinearMap‖ := by
        dsimp only [W']
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ ‖V‖⁻¹ * (‖V‖ * ‖W.toContinuousLinearMap‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ..) (by positivity)
      _ ≤ ‖V‖⁻¹ * (‖V‖ * 1) := by gcongr; exact W.norm_toContinuousLinearMap_le
      _ = 1 := by rw [mul_one, inv_mul_cancel₀ hVnorm.ne']
  have htested := (hQ m Q).2 d W' hW'
  have hmul := mul_le_mul_of_nonneg_left htested (norm_nonneg V)
  have hrescale (j : Fin d) : ‖Q (V (W (unitVec ℝ j)))‖ = ‖V‖ * ‖Q (W' (unitVec ℝ j))‖ := by
    dsimp only [W']
    rw [smul_apply, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), ← mul_assoc, mul_inv_cancel₀ hVnorm.ne', one_mul]
    rfl
  simp_rw [hrescale, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg V)]
  calc
    _ ≤ ‖V‖ * (90 * c.K * ‖Q‖) := hmul
    _ ≤ ‖V‖ * (90 * c.K * 1) := by gcongr
    _ = 90 * c.K * ‖V‖ := by ring

end ScalarPlusNuclear.Proofs
