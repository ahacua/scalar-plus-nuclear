import ScalarPlusNuclear.Proofs.WishartSymmetrization

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace ScalarPlusNuclear.Proofs

/-- Integrate a conditional comparison estimate, using the Gaussian operator
norm tail to handle the threshold on the second factor. -/
theorem gaussianWishart_finiteSupportPositivePart_div_le
    {ι : Type} [Fintype ι] {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (A : ι → EuclideanMatrix n n) {ξ θ ε : ℝ} (hθ : 0 ≤ θ) (hε : 0 ≤ ε)
    (hsmall : 48 * θ ≤ ξ / 2)
    (hcompare : ∀ H : EuclideanMatrix n k,
      (∫ G, finiteSupportPositivePart A ((n : ℝ) * (ξ / 2))
          (frobeniusEncode (frobeniusDecode G * (frobeniusDecode H)ᵀ +
            frobeniusDecode H * (frobeniusDecode G)ᵀ)) ∂stdGaussian (EuclideanMatrix n k)) ≤
        4 * ‖gaussianMatrixApply H‖ * Real.sqrt n * ε +
          max 0 (4 * ‖gaussianMatrixApply H‖ * Real.sqrt n * θ - (n : ℝ) * (ξ / 2))) :
    let C := frobeniusEncode ((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
    (∫ G : EuclideanMatrix n k, finiteSupportPositivePart A ((n : ℝ) * (ξ / 2))
      (gaussianWishart G - C) ∂stdGaussian (EuclideanMatrix n k)) / (n : ℝ) ≤
        52 * ε + 4 * θ * Real.sqrt n * (1 / 4 : ℝ) ^ n := by
  intro C
  let μ := stdGaussian (EuclideanMatrix n k)
  let r (H : EuclideanMatrix n k) := ‖gaussianMatrixApply H‖
  let a := (n : ℝ) * (ξ / 2)
  let F (p : EuclideanMatrix n k × EuclideanMatrix n k) :=
    finiteSupportPositivePart A a (frobeniusEncode (frobeniusDecode p.1 * (frobeniusDecode p.2)ᵀ +
      frobeniusDecode p.2 * (frobeniusDecode p.1)ᵀ))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr : Integrable r μ := (gaussianMatrixApply_norm_memLp_two n k).integrable (by norm_num)
  let t := 4 * Real.sqrt n * θ
  let b (H : EuclideanMatrix n k) := max 0 (t * r H - a)
  have hsqrt := Real.mul_self_sqrt (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht_small : t * (12 * Real.sqrt n) ≤ a := by
    calc
      _ = (n : ℝ) * (48 * θ) := by dsimp [t]; linear_combination (48 * θ) * hsqrt
      _ ≤ a := mul_le_mul_of_nonneg_left hsmall hn'.le
  have hb : Integrable b μ := by
    simpa only [b, Pi.sub_apply, max_comm] using ((hr.const_mul t).sub (integrable_const a)).pos_part
  have hbmean : (∫ H, b H ∂μ) ≤ t * ((n : ℝ) * (1 / 4 : ℝ) ^ n) := by
    simpa [b, r, mul_assoc] using integral_gaussianMatrix_opNorm_shift_posPart_le hk ht ht_small
  have hmean : (∫ H, r H ∂μ) ≤ 13 * Real.sqrt n := gaussianMatrix_opNorm_mean_le hn hk
  have hpoint (H : EuclideanMatrix n k) :
      (∫ G, F (G, H) ∂μ) ≤ (4 * Real.sqrt n * ε) * r H + b H := by
    simpa [F, r, a, b, t, mul_assoc, mul_left_comm, mul_comm] using hcompare H
  apply (div_le_iff₀ hn').2
  refine (integral_gaussianWishart_finiteSupportPositivePart_le_polarized A a).trans ?_
  have hF : Integrable F (μ.prod μ) := integrable_polarizedWishart_finiteSupportPositivePart A a
  calc
    _ ≤ ∫ H, (4 * Real.sqrt n * ε) * r H + b H ∂μ :=
      integral_mono hF.integral_prod_right ((hr.const_mul _).add hb) hpoint
    _ = (4 * Real.sqrt n * ε) * (∫ H, r H ∂μ) + (∫ H, b H ∂μ) := by
      rw [integral_add (hr.const_mul _) hb, integral_const_mul]
    _ ≤ (4 * Real.sqrt n * ε) * (13 * Real.sqrt n) + t * ((n : ℝ) * (1 / 4 : ℝ) ^ n) :=
      add_le_add (mul_le_mul_of_nonneg_left hmean (by positivity)) hbmean
    _ = _ := by
      dsimp [t]
      linear_combination (52 * ε) * hsqrt

end ScalarPlusNuclear.Proofs
