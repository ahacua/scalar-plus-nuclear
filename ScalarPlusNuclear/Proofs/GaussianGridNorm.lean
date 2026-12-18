import ScalarPlusNuclear.Proofs.GaussianCotypeTransfer

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ScalarPlusNuclear.Proofs

variable {Ω X : Type} [Fintype Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem finite_expect_le_l2 [Nonempty Ω] (f : Ω → ℝ) :
    (𝔼 p, f p) ≤ Real.sqrt ((∑ p, f p ^ 2) / (Fintype.card Ω : ℝ)) := by
  let n : ℝ := Fintype.card Ω
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hr := Real.sqrt_pos.mpr hn
  rw [Fintype.expect_eq_sum_div_card, Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  change (∑ p, f p) / n ≤ _ / Real.sqrt n
  apply (div_le_div_iff₀ hn hr).mpr
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ f (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  change ∑ p, f p ≤ (Real.sqrt (∑ p, f p ^ 2)) * Real.sqrt n at h
  exact (mul_le_mul_of_nonneg_right h hr.le).trans_eq (by rw [mul_assoc, ← sq, Real.sq_sqrt hn.le])

/-- A grid with uniform Lipschitz quadrature controls the Gaussian norm of
the vector sums tested in the dual lifting argument. -/
theorem gaussianMean_le_two_gridL2 [Nonempty Ω] {d : ℕ} (x : Fin d → X)
    {C : ℝ} (hC : 0 < C) (hc : Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ C * gaussianMean x)
    (r : Ω → Hilb ℝ d)
    (hr : ∀ φ : Hilb ℝ d → ℝ, LipschitzWith 1 φ → φ 0 = 0 →
      |(𝔼 p, φ (r p)) - ∫ g, φ g ∂stdGaussian (Hilb ℝ d)| < (2 * C)⁻¹) :
    gaussianMean x ≤ 2 * Real.sqrt ((∑ p, ‖gaussianColumnMap x (r p)‖ ^ 2) / (Fintype.card Ω : ℝ)) := by
  let L := gaussianColumnMap x
  let s := Real.sqrt (∑ i, ‖x i‖ ^ 2)
  have hL : ‖L‖ ≤ s := gaussianColumnMap_norm x
  by_cases hz : s = 0
  · have hzero : L = 0 := norm_le_zero_iff.mp (hz ▸ hL)
    change (∫ g, ‖L g‖ ∂stdGaussian (Hilb ℝ d)) ≤ _
    simp [hzero]
    positivity
  have hs : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (fun h => hz h.symm)
  let φ (g : Hilb ℝ d) := ‖L g‖ / s
  have hφ : LipschitzWith 1 φ := by
    refine LipschitzWith.of_dist_le_mul fun g h => ?_
    simp only [φ, NNReal.coe_one, one_mul, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hs]
    apply (div_le_iff₀ hs).2
    rw [dist_eq_norm]
    exact (abs_norm_sub_norm_le _ _).trans (by
      rw [← map_sub]
      rw [mul_comm]
      exact L.le_of_opNorm_le hL _)
  have hφ₀ : φ 0 = 0 := by simp [φ]
  have hdiff := (abs_lt.mp (hr φ hφ hφ₀)).1
  have hsimp : (𝔼 p, φ (r p)) - (∫ g, φ g ∂stdGaussian (Hilb ℝ d)) =
      ((𝔼 p, ‖L (r p)‖) - gaussianMean x) / s := by
    simp only [φ, div_eq_mul_inv, Finset.expect_mul, integral_mul_const, sub_mul]
    rfl
  rw [hsimp, lt_div_iff₀ hs] at hdiff
  have hterm : (2 * C)⁻¹ * s ≤ gaussianMean x / 2 := by
    rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    exact hc.trans_eq (by ring)
  have hmean : gaussianMean x ≤ 2 * (𝔼 p, ‖L (r p)‖) := by
    linarith only [hdiff, hterm]
  exact hmean.trans (mul_le_mul_of_nonneg_left (finite_expect_le_l2 _) (by norm_num))

end ScalarPlusNuclear.Proofs
