import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

/-- The map taking Euclidean coordinates to their linear combination of the vectors. -/
def orthogonalSynthesis (v : ι → H) : EuclideanSpace ℝ ι →L[ℝ] H :=
  ∑ i, (EuclideanSpace.proj i).smulRight (v i)

@[simp] theorem orthogonalSynthesis_apply (v : ι → H) (z : EuclideanSpace ℝ ι) :
    orthogonalSynthesis v z = ∑ i, z i • v i := by
  simp [orthogonalSynthesis]

theorem orthogonalSynthesis_norm_sq (v : ι → H)
    (hv : Pairwise (fun i j => ⟪v i, v j⟫_ℝ = 0)) (z : EuclideanSpace ℝ ι) :
    ‖orthogonalSynthesis v z‖ ^ 2 = ∑ i, (z i) ^ 2 * ‖v i‖ ^ 2 := by
  classical
  rw [orthogonalSynthesis_apply, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      pow_two (z i), mul_assoc]
  · intro j _ hji
    simp only [real_inner_smul_left, real_inner_smul_right, hv hji.symm, mul_zero]
  · simp

theorem orthogonalSynthesis_norm_le (v : ι → H) (hv : Pairwise (fun i j => ⟪v i, v j⟫_ℝ = 0))
    (hnorm : ∀ i, ‖v i‖ ≤ 1) : ‖orthogonalSynthesis v‖ ≤ 1 := by
  refine (orthogonalSynthesis v).opNorm_le_bound zero_le_one fun z => ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    orthogonalSynthesis_norm_sq v hv, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  have hvi : ‖v i‖ ^ 2 ≤ (1 : ℝ) ^ 2 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr (hnorm i)
  simpa only [one_pow, mul_one] using mul_le_mul_of_nonneg_left hvi (sq_nonneg (z i))

end ScalarPlusNuclear.Proofs
