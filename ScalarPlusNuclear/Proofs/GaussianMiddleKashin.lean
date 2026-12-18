import ScalarPlusNuclear.Proofs.AdaptiveBlocks
import ScalarPlusNuclear.Proofs.Blocks

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

/-- The first absolute moment of a standard real Gaussian. -/
def gaussianAbsoluteMoment : ℝ := ∫ t : ℝ, |t| ∂gaussianReal 0 1

theorem gaussianAbsoluteMoment_pos : 0 < gaussianAbsoluteMoment := by
  have hnon : 0 ≤ gaussianAbsoluteMoment := integral_nonneg (fun t => abs_nonneg t)
  refine lt_of_le_of_ne hnon ?_
  intro h
  have hi : Integrable (fun t : ℝ => |t|) (gaussianReal 0 1) := by
    simpa only [Real.norm_eq_abs, id_eq] using
      (IsGaussian.integrable_id (μ := gaussianReal 0 1)).norm
  have hz := (integral_eq_zero_iff_of_nonneg (fun t : ℝ => abs_nonneg t) hi).mp h.symm
  have hzero : (id : ℝ → ℝ) =ᵐ[gaussianReal 0 1] 0 := by
    filter_upwards [hz] with x hx
    exact abs_eq_zero.mp hx
  have hv := (variance_congr hzero).trans (variance_zero (gaussianReal 0 1))
  rw [variance_id_gaussianReal] at hv
  norm_num at hv

private theorem stdGaussian_integral_norm_inner {d : ℕ} (h : Hilb ℝ d) :
    (∫ g : Hilb ℝ d, ‖⟪h, g⟫_ℝ‖ ∂stdGaussian (Hilb ℝ d)) =
      ‖h‖ * gaussianAbsoluteMoment := by
  let L := innerSL ℝ h
  let μ := stdGaussian (Hilb ℝ d)
  have hmap : μ.map L = (gaussianReal 0 1).map (‖h‖ * ·) := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, gaussianReal_map_const_mul, innerSL_apply_norm]
    simp only [mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    exact Real.coe_toNNReal _ (sq_nonneg _)
  change (∫ g, ‖L g‖ ∂μ) = _
  rw [← integral_map L.continuous.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun t : ℝ => ‖t‖) (μ.map L)), hmap,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg h), integral_const_mul,
    gaussianAbsoluteMoment]

/-- Gaussian row error bounds the mean L¹ norm from below on the middle summand. -/
theorem middle_kashin_of_rowError {d j : ℕ} (b : ACBlock d)
    (hiso : ∀ h, meanPair (b.I h) (b.I h) = ‖h‖ ^ 2) (herr : RowError b j)
    (z : Coordinates b.N) (hz : z ∈ b.H) :
    (gaussianAbsoluteMoment - (1 / 2 : ℝ) ^ j) * Real.sqrt (meanPair z z) ≤ meanL1 z := by
  obtain ⟨h, rfl⟩ := hz
  let L := innerSL ℝ h
  let φ (g : Hilb ℝ d) := ‖L g‖
  have hLip : LipschitzWith ‖L‖₊ φ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (lipschitzWith_one_norm.dist_le_mul (L x) (L y)).trans
      (by simpa only [NNReal.coe_one, one_mul, coe_nnnorm] using L.dist_le_opNorm x y)
  have hh := herr φ ‖L‖₊ hLip (fun a ha g => by
    simp only [φ, map_smul, norm_smul, Real.norm_of_nonneg ha])
  have havg : b.rowAverage φ = meanL1 (b.I h) := by
    simp [ACBlock.rowAverage, meanL1, φ, L, inner_row, Real.norm_eq_abs]
  have hmean : (∫ x, φ x ∂stdGaussian (Hilb ℝ d)) = ‖h‖ * gaussianAbsoluteMoment :=
    stdGaussian_integral_norm_inner h
  rw [havg, hmean, coe_nnnorm, show ‖L‖ = ‖h‖ from innerSL_apply_norm ℝ h] at hh
  rw [hiso h, Real.sqrt_sq (norm_nonneg h)]
  linarith [(abs_le.mp hh).1]

/-- The middle summand has one positive Kashin constant once the row error
threshold is sufficiently small, uniformly in the Euclidean dimension. -/
theorem exists_uniform_middle_kashin :
    ∃ κ : ℝ, 0 < κ ∧ ∃ j₀ : ℕ, ∀ ⦃d j : ℕ⦄, j₀ ≤ j → ∀ b : ACBlock d,
      (∀ h, meanPair (b.I h) (b.I h) = ‖h‖ ^ 2) → RowError b j →
      ∀ z ∈ b.H, κ * Real.sqrt (meanPair z z) ≤ meanL1 z := by
  let κ := gaussianAbsoluteMoment / 2
  have hκ : 0 < κ := half_pos gaussianAbsoluteMoment_pos
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 ((tendsto_order.mp hlim).2 κ hκ)
  refine ⟨κ, hκ, j₀, fun d j hj b hi hr z hz => ?_⟩
  have hj' := hj₀ j hj
  apply le_trans (mul_le_mul_of_nonneg_right (show κ ≤
    gaussianAbsoluteMoment - (1 / 2 : ℝ) ^ j from by dsimp [κ] at *; linarith)
    (Real.sqrt_nonneg _))
  exact middle_kashin_of_rowError b hi hr z hz

end ScalarPlusNuclear.Proofs
