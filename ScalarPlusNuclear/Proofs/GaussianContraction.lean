import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {K H Y : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [FiniteDimensional ℝ K] in
private theorem exists_gaussian_noise_synthesis (R : K →L[ℝ] H) (hR : ‖R‖ ≤ 1) :
    ∃ (m : ℕ) (B : EuclideanSpace ℝ (Fin m) →L[ℝ] H), ∀ x : H,
      ‖(innerSL ℝ x).comp R‖ ^ 2 + ‖(innerSL ℝ x).comp B‖ ^ 2 = ‖x‖ ^ 2 := by
  let D : H →L[ℝ] H := 1 - R.comp R.adjoint
  have hquad (x : H) : ⟪D x, x⟫_ℝ = ‖x‖ ^ 2 - ‖R.adjoint x‖ ^ 2 := by
    have ha := R.adjoint.apply_norm_sq_eq_inner_adjoint_left x
    rw [ContinuousLinearMap.adjoint_adjoint] at ha
    change ‖R.adjoint x‖ ^ 2 = ⟪(R.comp R.adjoint) x, x⟫_ℝ at ha
    change ⟪x - (R.comp R.adjoint) x, x⟫_ℝ = _
    rw [inner_sub_left, real_inner_self_eq_norm_sq, ← ha]
  have hD : D.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff']
    refine ⟨?_, fun x => ?_⟩
    · change (1 - R.comp R.adjoint).adjoint = 1 - R.comp R.adjoint
      simp [map_sub, ContinuousLinearMap.adjoint_one]
    · have hle : ‖R.adjoint x‖ ≤ ‖x‖ := by
        calc
          _ ≤ ‖R.adjoint‖ * ‖x‖ := R.adjoint.le_opNorm x
          _ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg _) (by simpa using hR)
      rw [hquad, sub_nonneg]
      exact pow_le_pow_left₀ (norm_nonneg _) hle _
  obtain ⟨m, u, hu⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp hD
  let B : EuclideanSpace ℝ (Fin m) →L[ℝ] H :=
    ∑ i, (EuclideanSpace.proj i).smulRight (u i)
  refine ⟨m, B, fun x => ?_⟩
  have hB (i : Fin m) : B (EuclideanSpace.basisFun (Fin m) ℝ i) = u i := by
    simp [B, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply, ite_smul]
  have hBnorm : ‖(innerSL ℝ x).comp B‖ ^ 2 = ⟪D x, x⟫_ℝ := by
    rw [(EuclideanSpace.basisFun (Fin m) ℝ).norm_dual, hu]
    simp_rw [ContinuousLinearMap.comp_apply, hB, sum_apply, sum_inner,
      innerSL_apply_apply, InnerProductSpace.rankOne_apply, real_inner_smul_left, ← pow_two]
    congr 1 with i
    rw [real_inner_comm x]
  rw [ContinuousLinearMap.innerSL_apply_comp, innerSL_apply_norm, hBnorm, hquad]
  ring

variable [MeasurableSpace K] [BorelSpace K] [MeasurableSpace H] [BorelSpace H]

omit [CompleteSpace K] in
private theorem map_gaussian_noise_synthesis {m : ℕ} (R : K →L[ℝ] H)
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] H)
    (hcov : ∀ t : H, ‖(innerSL ℝ t).comp R‖ ^ 2 + ‖(innerSL ℝ t).comp B‖ ^ 2 = ‖t‖ ^ 2) :
    ((stdGaussian K).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))).map (R.coprod B) =
      stdGaussian H := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_eq_charFunDual_toDualMap, charFunDual_map, charFunDual_prod]
  simp only [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.coprod_comp_inl,
    ContinuousLinearMap.coprod_comp_inr, charFunDual_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add]
  change Complex.exp (-(↑‖(innerSL ℝ t).comp R‖ : ℂ) ^ 2 / 2 +
    -(↑‖(innerSL ℝ t).comp B‖ : ℂ) ^ 2 / 2) = _
  congr 1
  have ht := congrArg (fun x : ℝ => (x : ℂ)) (hcov t)
  push_cast at ht
  linear_combination - ht / 2

/-- A contraction between finite-dimensional real Hilbert spaces can only
decrease the expected norm after any bounded linear test map. -/
theorem integral_norm_stdGaussian_comp_le (R : K →L[ℝ] H) (hR : ‖R‖ ≤ 1)
    (L : H →L[ℝ] Y) :
    (∫ x, ‖L (R x)‖ ∂stdGaussian K) ≤ ∫ y, ‖L y‖ ∂stdGaussian H := by
  obtain ⟨m, B, hcov⟩ := exists_gaussian_noise_synthesis R hR
  let J := EuclideanSpace ℝ (Fin m)
  let μ := stdGaussian K
  let ν := stdGaussian J
  let Q := R.coprod B
  let f (x : K) (y : J) := ‖L (R x + B y)‖
  have hmap := map_gaussian_noise_synthesis R B hcov
  have hf (x : K) : Integrable (f x) ν := by
    simpa only [f, map_add, ContinuousLinearMap.comp_apply, Pi.add_apply, id_eq] using
      ((integrable_const (L (R x))).add
        ((L.comp B).integrable_comp (IsGaussian.integrable_id (μ := ν)))).norm
  have hfprod : Integrable (fun p : K × J => f p.1 p.2) (μ.prod ν) :=
    (integrable_continuousLinearMap_prod (L := L.comp Q) IsGaussian.integrable_id
      IsGaussian.integrable_id).norm
  have hplus (x : K) : (∫ y, f x (-y) ∂ν) = ∫ y, f x y ∂ν := by
    let neg : J ≃ₗᵢ[ℝ] J := LinearIsometryEquiv.neg ℝ
    have hneg : ν.map neg = ν := stdGaussian_map neg
    change (∫ y, f x (neg y) ∂ν) = _
    rw [← integral_map (φ := neg) neg.continuous.aemeasurable
      (by fun_prop : AEStronglyMeasurable (f x) (ν.map neg)), hneg]
  have hmid (x : K) :
      ‖L (R x)‖ ≤ ∫ y, f x y ∂ν := by
    have hpt (y : J) : 2 * ‖L (R x)‖ ≤ f x y + f x (-y) := by
      have heq : L (R x + B y) + L (R x + B (-y)) = (2 : ℝ) • L (R x) := by
        simp only [map_add, map_neg, two_smul]
        abel
      have h := norm_add_le (L (R x + B y)) (L (R x + B (-y)))
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
      exact h
    have hnegInt : Integrable (fun y => f x (-y)) ν := by
      let neg : J ≃ₗᵢ[ℝ] J := LinearIsometryEquiv.neg ℝ
      have hneg : MeasurePreserving neg ν ν := ⟨neg.continuous.measurable, stdGaussian_map neg⟩
      change Integrable (f x ∘ neg) ν
      exact hneg.integrable_comp_of_integrable (hf x)
    have h := integral_mono (integrable_const (2 * ‖L (R x)‖)) ((hf x).add hnegInt) hpt
    simp only [Pi.add_apply] at h
    rw [integral_add (hf x) hnegInt, hplus] at h
    simp only [integral_const, probReal_univ, one_smul] at h
    linarith
  calc
    _ ≤ ∫ x, (∫ y, f x y ∂ν) ∂μ :=
      integral_mono ((L.comp R).integrable_comp IsGaussian.integrable_id).norm
        hfprod.integral_prod_left hmid
    _ = ∫ p : K × J, f p.1 p.2 ∂μ.prod ν := (integral_prod _ hfprod).symm
    _ = _ := by
      change (∫ p, ‖L (Q p)‖ ∂μ.prod ν) = _
      rw [← integral_map Q.continuous.aemeasurable L.continuous.norm.aestronglyMeasurable]
      rw [hmap]

end ScalarPlusNuclear.Proofs
