import ScalarPlusNuclear.Proofs.SparseProjectionTrace

noncomputable section

open scoped Matrix

namespace ScalarPlusNuclear.Proofs

theorem submoduleProjectionMatrix_mulVec_sq_le {m : ℕ} (Q : Submodule ℝ (Hilb ℝ m))
    (x : Fin m → ℝ) : ∑ j, (submoduleProjectionMatrix Q *ᵥ x) j ^ 2 ≤ ∑ j, x j ^ 2 := by
  let y : Hilb ℝ m := WithLp.toLp 2 x
  have hy : (Q.starProjection y).ofLp = submoduleProjectionMatrix Q *ᵥ x := by
    rw [← toEuclideanCLM_submoduleProjectionMatrix Q, Matrix.ofLp_toEuclideanCLM]
  rw [← hy, ← EuclideanSpace.real_norm_sq_eq]
  change ‖Q.starProjection y‖ ^ 2 ≤ ∑ j, y j ^ 2
  rw [← EuclideanSpace.real_norm_sq_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) (Q.norm_starProjection_apply_le y) 2

end ScalarPlusNuclear.Proofs
