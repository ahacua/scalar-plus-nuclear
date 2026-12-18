import ScalarPlusNuclear.Proofs.GaussianRademacher
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private def clipped (t a : ℝ) := max (-t) (min a t)

private theorem clipped_eq {t a : ℝ} (h : |a| ≤ t) : clipped t a = a := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  rw [clipped, min_eq_left h₂, max_eq_right h₁]

private theorem clipped_abs_le {t a : ℝ} (h : 0 ≤ t) : |clipped t a| ≤ t :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private theorem clipped_abs_le_abs {t a : ℝ} (h : 0 ≤ t) : |clipped t a| ≤ |a| :=
  abs_le.mpr ⟨(le_min (neg_abs_le _) ((neg_nonpos.mpr (abs_nonneg _)).trans h)).trans
    (le_max_right _ _), max_le ((neg_nonpos.mpr h).trans (abs_nonneg _))
      ((min_le_left _ _).trans (le_abs_self _))⟩

private theorem clipped_increment_abs_le {t a : ℝ} (ht : 0 ≤ t) :
    |clipped (2 * t) a - clipped t a| ≤ t := by
  by_cases ha : a ≤ -t
  · have h₁ : clipped t a = -t := by
      rw [clipped, min_eq_left (by linarith), max_eq_left ha]
    have h₂ : clipped (2 * t) a ≤ -t := max_le (by linarith) ((min_le_left _ _).trans ha)
    have h₃ : -(2 * t) ≤ clipped (2 * t) a := le_max_left _ _
    rw [h₁, abs_le]
    constructor <;> linarith
  by_cases ha' : t ≤ a
  · have h₁ : clipped t a = t := by
      rw [clipped, min_eq_right ha', max_eq_right (by linarith)]
    have h₂ : t ≤ clipped (2 * t) a := (le_min ha' (by linarith)).trans (le_max_right _ _)
    have h₃ : clipped (2 * t) a ≤ 2 * t := max_le (by linarith) (min_le_right _ _)
    rw [h₁, abs_le]
    constructor <;> linarith
  have habs : |a| ≤ t := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [clipped_eq habs, clipped_eq (habs.trans (by linarith)), sub_self, abs_zero]
  exact ht

private theorem rademacherMean_nonneg {d : ℕ} (x : Fin d → X) : 0 ≤ rademacherMean x := by
  rw [rademacherMean_eq_sign_average]
  positivity

/-- Integrating the dyadic increments of truncated Gaussian coefficients
bounded by the corresponding Gaussian tail mask gives a uniform comparison. -/
theorem gaussianMean_le_of_tail_mask_bounds {C T : ℝ} (hC : 0 ≤ C) (hT : 0 < T)
    (hmask : ∀ (d : ℕ) (x : Fin d → X) (n : ℕ),
      (∫ g : Hilb ℝ d, rademacherMean (fun i => if T * 2 ^ n < |g i| then x i else 0)
        ∂stdGaussian (Hilb ℝ d)) ≤ C * ((2 : ℝ)⁻¹) ^ (n + n) * rademacherMean x) :
    ∀ (d : ℕ) (x : Fin d → X), gaussianMean x ≤ T * (1 + 2 * C) * rademacherMean x := by
  intro d x
  let μ := stdGaussian (Hilb ℝ d)
  let R := rademacherMean x
  have hR : 0 ≤ R := rademacherMean_nonneg x
  let t (n : ℕ) : ℝ := T * 2 ^ n
  have ht (n : ℕ) : 0 ≤ t n := by dsimp [t]; positivity
  let a (n : ℕ) (g : Hilb ℝ d) :=
    rademacherMean (fun i => clipped (t n) (g i) • x i)
  let M (n : ℕ) (g : Hilb ℝ d) :=
    rademacherMean (fun i => if t n < |g i| then x i else 0)
  have ha_nonneg (n : ℕ) (g : Hilb ℝ d) : 0 ≤ a n g := rademacherMean_nonneg _
  have ha_cont (n : ℕ) : Continuous (a n) := by
    simp only [a, rademacherMean_eq_sign_average, clipped]
    fun_prop
  have ha_le (n : ℕ) (g : Hilb ℝ d) : a n g ≤ t n * R :=
    rademacherMean_bounded_multipliers x _ (ht n) (fun _ => clipped_abs_le (ht n))
  have haInt (n : ℕ) : Integrable (a n) μ :=
    Integrable.of_bound (ha_cont n).aestronglyMeasurable (t n * R)
      (ae_of_all _ fun g => by simpa only [Real.norm_of_nonneg (ha_nonneg n g)] using ha_le n g)
  have hMInt (n : ℕ) : Integrable (M n) μ := by
    let p (g : Hilb ℝ d) (i : Fin d) := t n < |g i|
    let f (e : Fin d → Bool) := rademacherMean (fun i => if e i then x i else 0)
    have hmeas (i : Fin d) : MeasurableSet {g : Hilb ℝ d | p g i} := by
      dsimp only [p]
      exact measurableSet_lt measurable_const (by fun_prop)
    have hsel : Measurable (fun (g : Hilb ℝ d) (i : Fin d) => if p g i then true else false) :=
      Measurable.of_eval (fun i => Measurable.ite (hmeas i) measurable_const measurable_const)
    have hM : M n = fun g => f (fun i => if p g i then true else false) := by
      funext g
      dsimp only [M, f]
      congr 1
      funext i
      by_cases h : p g i <;> simp_all [p]
    refine Integrable.of_bound (by rw [hM]; exact ((measurable_of_countable f).comp hsel).aestronglyMeasurable)
      R (ae_of_all _ fun g => ?_)
    have hs (i : Fin d) : |if p g i then (1 : ℝ) else 0| ≤ 1 := by split <;> norm_num
    rw [Real.norm_of_nonneg (rademacherMean_nonneg _)]
    have hcontract := rademacherMean_contraction x (fun i => if p g i then 1 else 0) hs
    simpa only [M, p, ite_smul, one_smul, zero_smul] using hcontract
  have hstep (n : ℕ) (g : Hilb ℝ d) : a (n + 1) g ≤ a n g + t n * M n g := by
    let y (i : Fin d) := clipped (t n) (g i) • x i
    let z (i : Fin d) := if t n < |g i| then x i else 0
    let Δ (i : Fin d) := clipped (2 * t n) (g i) - clipped (t n) (g i)
    have ht' : t (n + 1) = 2 * t n := by simp only [t, pow_succ]; ring
    have hyz : (fun i => clipped (t (n + 1)) (g i) • x i) = fun i => y i + Δ i • z i := by
      funext i
      by_cases hi : t n < |g i|
      · simp only [ht', y, z, Δ, ite_eq_left hi, sub_smul]
        abel
      · have hi' := le_of_not_gt hi
        have hi₂ : |g i| ≤ 2 * t n := hi'.trans (by linarith [ht n])
        simp [z, y, ht', hi, clipped_eq hi', clipped_eq hi₂]
    have h₁ := rademacherMean_add_le y (fun i => Δ i • z i)
    have h₂ := rademacherMean_bounded_multipliers z Δ (ht n)
      (fun _ => clipped_increment_abs_le (ht n))
    change rademacherMean (fun i => clipped (t (n + 1)) (g i) • x i) ≤ _
    rw [hyz]
    exact h₁.trans (add_le_add (le_refl _) h₂)
  let L (n : ℕ) := ∫ g, a n g ∂μ
  have hL0 : L 0 ≤ T * R := by
    calc
      _ ≤ ∫ g, t 0 * R ∂μ := integral_mono (haInt 0) (integrable_const _) (ha_le 0)
      _ = _ := by simp [t]
  have hLstep (n : ℕ) : L (n + 1) ≤ L n + (T * C * R) * ((2 : ℝ)⁻¹) ^ n := by
    have h := integral_mono (haInt (n + 1)) ((haInt n).add ((hMInt n).const_mul (t n))) (hstep n)
    change L (n + 1) ≤ ∫ g, a n g + t n * M n g ∂μ at h
    rw [integral_add (haInt n) ((hMInt n).const_mul (t n)), integral_const_mul] at h
    refine h.trans (add_le_add (le_refl (L n))
      (mul_le_mul_of_nonneg_left (hmask d x n) (ht n)) |>.trans_eq ?_)
    congr 1
    have hpow : (2 : ℝ) ^ n * ((2 : ℝ)⁻¹) ^ (n + n) = ((2 : ℝ)⁻¹) ^ n := by
      rw [pow_add, ← mul_assoc, ← mul_pow]
      norm_num
    calc
      _ = (T * C * R) * ((2 : ℝ) ^ n * ((2 : ℝ)⁻¹) ^ (n + n)) := by dsimp [t, R]; ring
      _ = _ := by rw [hpow]
  have hLn (n : ℕ) : L n ≤ T * R + (T * C * R) * (2 - 2 * ((2 : ℝ)⁻¹) ^ n) := by
    induction n with
    | zero => simpa using hL0
    | succ n ih =>
        apply (hLstep n).trans
        apply (add_le_add ih (le_refl _)).trans_eq
        rw [pow_succ]
        ring
  have hLbound (n : ℕ) : L n ≤ T * (1 + 2 * C) * R := by
    have hpos : 0 ≤ (T * C * R) * (2 * ((2 : ℝ)⁻¹) ^ n) := by positivity
    linarith [hLn n]
  have hdom (n : ℕ) (g : Hilb ℝ d) : ‖a n g‖ ≤ ‖WithLp.ofLp g‖ * R := by
    rw [Real.norm_of_nonneg (ha_nonneg n g)]
    refine rademacherMean_bounded_multipliers x _ (norm_nonneg _) fun i =>
      (clipped_abs_le_abs (ht n)).trans ?_
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp g) i
  have hdomInt : Integrable (fun g : Hilb ℝ d => ‖WithLp.ofLp g‖ * R) μ := by
    let P := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.toContinuousLinearMap
    exact (P.integrable_comp (IsGaussian.integrable_id (μ := μ))).norm.mul_const _
  have htx : Tendsto t atTop atTop := by
    simpa only [t, mul_comm T] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ))).atTop_mul_const hT
  have hlim (g : Hilb ℝ d) :
      Tendsto (fun n => a n g) atTop (𝓝 (rademacherMean (fun i => g i • x i))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_atTop.mp htx) ‖WithLp.ofLp g‖] with n hn
    simp only [a]
    congr 1
    funext i
    rw [clipped_eq ((show |g i| ≤ ‖WithLp.ofLp g‖ by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp g) i).trans hn)]
  rw [gaussianMean_eq_integral_rademacherMean]
  exact le_of_tendsto (tendsto_integral_of_dominated_convergence _
    (fun n => (ha_cont n).aestronglyMeasurable) hdomInt
    (fun n => ae_of_all _ (hdom n)) (ae_of_all _ hlim))
    (Eventually.of_forall hLbound)

end ScalarPlusNuclear.Proofs
