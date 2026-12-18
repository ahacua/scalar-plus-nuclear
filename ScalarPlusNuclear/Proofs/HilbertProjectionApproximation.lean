import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {H K ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] [Fintype ι]

/-- The error of projecting before a Hilbert operator is controlled by the
distances of its adjoint basis images from the projection subspace. -/
theorem norm_sub_comp_starProjection_le_of_infDist (R : K →L[ℝ] H)
    (b : OrthonormalBasis ι ℝ H) (W : Submodule ℝ K) [W.HasOrthogonalProjection]
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i, Metric.infDist (R.adjoint (b i)) (W : Set K) ≤ δ) :
    ‖R - R.comp W.starProjection‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * δ := by
  have hB : 0 ≤ Real.sqrt (Fintype.card ι : ℝ) * δ := mul_nonneg (Real.sqrt_nonneg _) hδ
  refine (R - R.comp W.starProjection).opNorm_le_bound hB fun x => ?_
  let z := (R - R.comp W.starProjection) x
  change ‖z‖ ≤ _
  have hi (i : ι) : ‖⟪b i, z⟫_ℝ‖ ≤ δ * ‖x‖ := by
    have he : ⟪b i, z⟫_ℝ =
        ⟪R.adjoint (b i) - W.starProjection (R.adjoint (b i)), x⟫_ℝ := by
      change ⟪b i, R x - R (W.starProjection x)⟫_ℝ = _
      simp only [inner_sub_right, inner_sub_left, W.inner_starProjection_left_eq_right,
        ContinuousLinearMap.adjoint_inner_left]
    have hd : ‖R.adjoint (b i) - W.starProjection (R.adjoint (b i))‖ ≤ δ := by
      rw [← dist_eq_norm, W.dist_starProjection_eq_infDist]
      exact h i
    rw [he]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hB (norm_nonneg _))
  rw [← b.sum_sq_norm_inner_right]
  calc
    _ ≤ ∑ _ : ι, (δ * ‖x‖) ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hi i) 2
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _), mul_assoc]

theorem norm_sub_comp_starProjection_le_of_approx (R : K →L[ℝ] H)
    (b : OrthonormalBasis ι ℝ H) (W : Submodule ℝ K) [W.HasOrthogonalProjection]
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i, ∃ w : W, ‖R.adjoint (b i) - (w : K)‖ ≤ δ) :
    ‖R - R.comp W.starProjection‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * δ := by
  refine norm_sub_comp_starProjection_le_of_infDist R b W hδ fun i => ?_
  obtain ⟨w, hw⟩ := h i
  exact (Metric.infDist_le_dist_of_mem w.property).trans (by rwa [dist_eq_norm])

end ScalarPlusNuclear.Proofs
