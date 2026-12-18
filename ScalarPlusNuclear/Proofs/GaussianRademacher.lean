import ScalarPlusNuclear.Proofs.CotypeAveraging
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

noncomputable section

open MeasureTheory ProbabilityTheory

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def gaussianColumnMap {d : ℕ} (x : Fin d → X) : Hilb ℝ d →L[ℝ] X :=
  ∑ i, (EuclideanSpace.proj i).smulRight (x i)

theorem gaussianColumnMap_apply {d : ℕ} (x : Fin d → X) (g : Hilb ℝ d) :
    gaussianColumnMap x g = ∑ i, g i • x i := by
  simp [gaussianColumnMap, sum_apply]

/-- The Gaussian norm average over a fixed finite Euclidean coordinate space. -/
def gaussianMean {d : ℕ} (x : Fin d → X) : ℝ :=
  ∫ g : Hilb ℝ d, ‖gaussianColumnMap x g‖ ∂stdGaussian (Hilb ℝ d)

private def coordinateSigns {d : ℕ} (e : Fin d → Bool) : Hilb ℝ d ≃ₗᵢ[ℝ] Hilb ℝ d :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin d =>
    if e i then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

private theorem coordinateSigns_apply {d : ℕ} (e : Fin d → Bool) (g : Hilb ℝ d) (i : Fin d) :
    coordinateSigns e g i = (if e i then (1 : ℝ) else -1) * g i := by
  change (if e i then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ) (g i) = _
  cases e i <;> simp

/-- Independent auxiliary signs can be averaged into the Gaussian expectation
because the standard Gaussian measure is invariant under all coordinate sign changes. -/
theorem gaussianMean_eq_integral_rademacherMean {d : ℕ} (x : Fin d → X) :
    gaussianMean x = ∫ g : Hilb ℝ d, rademacherMean (fun i => g i • x i)
      ∂stdGaussian (Hilb ℝ d) := by
  let μ := stdGaussian (Hilb ℝ d)
  let f (g : Hilb ℝ d) := ‖gaussianColumnMap x g‖
  let S (e : Fin d → Bool) := coordinateSigns e
  have hrepr (g : Hilb ℝ d) :
      rademacherMean (fun i => g i • x i) = (∑ e : Fin d → Bool, f (S e g)) / (2 : ℝ) ^ d := by
    rw [rademacherMean_eq_sign_average]
    simp only [f, S, gaussianColumnMap_apply, coordinateSigns_apply, smul_smul]
  have hInv (e : Fin d → Bool) : (∫ g, f (S e g) ∂μ) = gaussianMean x := by
    have hμ : μ.map (S e) = μ := stdGaussian_map (S e)
    have hf : Continuous f := (gaussianColumnMap x).continuous.norm
    rw [← integral_map (S e).continuous.measurable.aemeasurable hf.aestronglyMeasurable, hμ]
    rfl
  have hInt (e : Fin d → Bool) : Integrable (fun g => f (S e g)) μ := by
    have hi : Integrable (id : Hilb ℝ d → Hilb ℝ d) μ := IsGaussian.integrable_id
    exact ((gaussianColumnMap x).comp (S e).toContinuousLinearEquiv.toContinuousLinearMap |>.integrable_comp hi).norm
  simp_rw [hrepr]
  rw [integral_div, integral_finsetSum Finset.univ (fun e _ => hInt e)]
  simp only [hInv, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_comm, mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ d ≠ 0)]

/-- The Gaussian average is bounded by the Rademacher mean times the expected
maximum coordinate magnitude. -/
theorem gaussianMean_le_rademacherMean_mul_expected_max {d : ℕ} (x : Fin d → X) :
    gaussianMean x ≤
      (∫ g : Hilb ℝ d, ‖WithLp.ofLp g‖ ∂stdGaussian (Hilb ℝ d)) * rademacherMean x := by
  let μ := stdGaussian (Hilb ℝ d)
  rw [gaussianMean_eq_integral_rademacherMean, ← integral_mul_const]
  refine integral_mono ?_ ?_ fun g => ?_
  · simp_rw [rademacherMean_eq_sign_average]
    apply Integrable.div_const
    apply integrable_finsetSum
    intro e _
    let f (i : Fin d) := (if e i then (1 : ℝ) else -1) • x i
    have hEq (g : Hilb ℝ d) :
        ‖∑ i, (if e i then (1 : ℝ) else -1) • g i • x i‖ = ‖gaussianColumnMap f g‖ := by
      simp only [gaussianColumnMap_apply, f, smul_smul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (g i)]
    simp_rw [hEq]
    exact ((gaussianColumnMap f).integrable_comp (IsGaussian.integrable_id (μ := μ))).norm
  · let L := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.toContinuousLinearMap
    exact (L.integrable_comp (IsGaussian.integrable_id (μ := μ))).norm.mul_const _
  · exact rademacherMean_bounded_multipliers x (fun i => g i) (norm_nonneg _) fun i => by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp g) i

theorem stdGaussian_coordinate_map {d : ℕ} (i : Fin d) :
    (stdGaussian (Hilb ℝ d)).map (fun g : Hilb ℝ d => g i) = gaussianReal 0 1 := by
  classical
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  change (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (fun g => g i) = _
  simp [Measure.pi_map_eval]

private theorem sup_pow_le_sum_coordinate_pow {d : ℕ} (g : Hilb ℝ d) :
    ‖WithLp.ofLp g‖ ^ 8 ≤ ∑ i, |g i| ^ 8 := by
  let s := ∑ i, |g i| ^ 8
  let q := Real.sqrt (Real.sqrt (Real.sqrt s))
  have hs : 0 ≤ s := Finset.sum_nonneg (fun _ _ => by positivity)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hg : q ^ 8 = s := by
    change (Real.sqrt (Real.sqrt (Real.sqrt s))) ^ 8 = s
    rw [show (8 : ℕ) = 2 * 2 * 2 by decide, pow_mul, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hs]
  have hpoint (i : Fin d) : ‖g i‖ ≤ q := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by norm_num) hq
    rw [hg, Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun i => |g i| ^ 8) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  calc
    _ ≤ q ^ 8 := pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg hq).2 hpoint) _
    _ = _ := hg

/-- The eighth power of the expected largest coordinate is bounded by
the dimension times the eighth moment of a one-dimensional Gaussian. -/
theorem stdGaussian_expected_max_pow_eight_le (d : ℕ) :
    (∫ g : Hilb ℝ d, ‖WithLp.ofLp g‖ ∂stdGaussian (Hilb ℝ d)) ^ 8 ≤
      d * ∫ t : ℝ, |t| ^ 8 ∂gaussianReal 0 1 := by
  let μ := stdGaussian (Hilb ℝ d)
  let f (g : Hilb ℝ d) := ‖WithLp.ofLp g‖
  let K := ∫ t : ℝ, |t| ^ 8 ∂gaussianReal 0 1
  let q (g : Hilb ℝ d) := ∑ i, |g i| ^ 8
  have hi₀ : Integrable (fun t : ℝ => |t| ^ 8) (gaussianReal 0 1) :=
    integrable_pow_abs_of_mem_interior_integrableExpSet
      (X := id) (by simp) 8
  have hm (i : Fin d) :
      AEMeasurable (fun g : Hilb ℝ d => g i) μ := by fun_prop
  have hc i : Continuous (fun t : ℝ => |t| ^ (i : ℕ)) := by fun_prop
  have hi (i : Fin d) : Integrable (fun g : Hilb ℝ d => |g i| ^ 8) μ := by
    apply (integrable_map_measure (hc 8).aestronglyMeasurable (hm i)).mp
    change Integrable (fun t : ℝ => |t| ^ 8) ((stdGaussian (Hilb ℝ d)).map (fun g => g i))
    rwa [stdGaussian_coordinate_map]
  have hq : Integrable q μ := integrable_finsetSum _ (fun i _ => hi i)
  have hcont : Continuous f := by unfold f; fun_prop
  have hf : Integrable f μ := by
    let L := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.toContinuousLinearMap
    exact (L.integrable_comp (IsGaussian.integrable_id (μ := μ))).norm
  have hpow : Integrable (fun g => f g ^ 8) μ :=
    hq.mono' (hcont.pow 8).aestronglyMeasurable (ae_of_all _ fun g => by
      simpa only [f, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using
        sup_pow_le_sum_coordinate_pow g)
  have hcoord (i : Fin d) : (∫ g : Hilb ℝ d, |g i| ^ 8 ∂μ) = K := by
    rw [← integral_map (hm i) (hc 8).aestronglyMeasurable]
    change (∫ t : ℝ, |t| ^ 8 ∂(stdGaussian (Hilb ℝ d)).map (fun g => g i)) = K
    rw [stdGaussian_coordinate_map]
  calc
    _ ≤ ∫ g, f g ^ 8 ∂μ :=
      (convexOn_pow (𝕜 := ℝ) 8).map_integral_le (by fun_prop) isClosed_Ici
        (ae_of_all _ fun g => norm_nonneg _) hf hpow
    _ ≤ ∫ g, q g ∂μ := integral_mono hpow hq sup_pow_le_sum_coordinate_pow
    _ = _ := by
      rw [show q = (fun g : Hilb ℝ d => ∑ i, |g i| ^ 8) from rfl,
        integral_finsetSum Finset.univ (fun i _ => hi i)]
      simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl

end ScalarPlusNuclear.Proofs
