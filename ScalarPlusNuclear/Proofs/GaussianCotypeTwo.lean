import ScalarPlusNuclear.Proofs.BernoulliRademacher
import ScalarPlusNuclear.Proofs.GaussianCotypeFour
import ScalarPlusNuclear.Proofs.GaussianDyadic

noncomputable section

open MeasureTheory ProbabilityTheory

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Gaussian cotype two gives the first-moment Rademacher cotype-two
inequality used in the frozen statements. -/
theorem hasCotypeTwo_of_gaussian {B : ℝ} (hB : 0 ≤ B)
    (hG : ∀ (d : ℕ) (x : Fin d → X), Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ B * gaussianMean x) :
    HasCotypeTwo ℝ X := by
  obtain ⟨C, hC, h₄⟩ := exists_rademacher_fourth_bound_of_gaussian hB hG
  let K := ∫ t : ℝ, |t| ^ 8 ∂gaussianReal 0 1
  have hK : 0 ≤ K := integral_nonneg (fun a => pow_nonneg (abs_nonneg a) _)
  let T := 1 + K
  have hT : 0 < T := by dsimp [T]; linarith
  have hT1 : 1 ≤ T := by dsimp [T]; linarith
  have hK8 : K ≤ T ^ 8 := by
    have h := pow_le_pow_right₀ hT1 (show (1 : ℕ) ≤ 8 by decide)
    simp only [pow_one] at h
    exact le_trans (by dsimp [T]; linarith) h
  have hmask (d : ℕ) (x : Fin d → X) (n : ℕ) :
      (∫ g : Hilb ℝ d, rademacherMean (fun i => if T * 2 ^ n < |g i| then x i else 0)
        ∂stdGaussian (Hilb ℝ d)) ≤ C * ((2 : ℝ)⁻¹) ^ (n + n) * rademacherMean x := by
    let k : ℕ := 2 ^ (8 * n)
    let s : ℝ := 2 ^ n
    have hk : 0 < k := by dsimp [k]; positivity
    have hs : 0 < s := by dsimp [s]; positivity
    have hks : (k : ℝ) = s ^ 8 := by
      simp only [k, s, Nat.cast_pow, Nat.cast_ofNat]
      rw [← pow_mul, mul_comm n]
    have hroot : Real.sqrt (Real.sqrt k) = s ^ 2 := by
      have h42 : s ^ 8 = (s ^ 4) ^ 2 := by ring
      have h22 : s ^ 4 = (s ^ 2) ^ 2 := by ring
      rw [hks, h42, Real.sqrt_sq (by positivity), h22, Real.sqrt_sq (by positivity)]
    let p := gaussianTail (T * s)
    have hp : (p : ℝ) ≤ (k : ℝ)⁻¹ := calc
      _ ≤ K / (T * s) ^ 8 := gaussianTail_le_div_eighth (mul_pos hT hs)
      _ ≤ T ^ 8 / (T * s) ^ 8 := div_le_div_of_nonneg_right hK8 (by positivity)
      _ = _ := by
        rw [hks, mul_pow, div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 8 hT.ne'), one_mul]
    change (∫ g : Hilb ℝ d, rademacherMean (fun i => if T * s < |g i| then x i else 0)
      ∂stdGaussian (Hilb ℝ d)) ≤ _
    rw [integral_gaussian_tail_rademacherMean]
    have hb := bernoulliRademacherMean_le_of_small_probability h₄ x (⟨0, hk⟩ : Fin k) p hp
    rw [hroot] at hb
    apply le_of_mul_le_mul_left ?_ (pow_pos hs 2)
    refine hb.trans_eq ?_
    have hpows : s ^ 2 * ((2 : ℝ)⁻¹) ^ (n + n) = 1 := by
      have hs' : s * (2 : ℝ)⁻¹ ^ n = 1 := by
        dsimp [s]
        rw [← mul_pow]
        norm_num
      rw [pow_add, ← pow_two, ← mul_pow, hs', one_pow]
    calc
      _ = (s ^ 2 * ((2 : ℝ)⁻¹) ^ (n + n)) * (C * rademacherMean x) := by rw [hpows, one_mul]
      _ = _ := by ring
  let A : ℝ := T * (1 + 2 * C)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hcomp := gaussianMean_le_of_tail_mask_bounds hC.le hT hmask
  refine ⟨1 + B * A, by positivity, fun d x => ?_⟩
  rw [← rademacherMean_eq_sign_average]
  have hR : 0 ≤ rademacherMean x := by rw [rademacherMean_eq_sign_average]; positivity
  calc
    _ ≤ B * gaussianMean x := hG d x
    _ ≤ B * (A * rademacherMean x) := mul_le_mul_of_nonneg_left (hcomp d x) hB
    _ ≤ (1 + B * A) * rademacherMean x := by
      rw [← mul_assoc]
      gcongr
      linarith

end ScalarPlusNuclear.Proofs
