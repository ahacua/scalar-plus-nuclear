import ScalarPlusNuclear.Proofs.SparseProjectionGramApproximation
import ScalarPlusNuclear.Proofs.SignedPermutationAverage
import ScalarPlusNuclear.Proofs.OrthogonalFrameMarginal

noncomputable section

open Matrix
open Filter
open scoped InnerProductSpace Matrix Topology

namespace ScalarPlusNuclear.Proofs

private theorem matrixPadLeft_one_unitVec_left {k r n : ℕ} (e : Fin k ⊕ Fin r ≃ Fin n)
    (j : Fin k) : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (matrixPadLeft e 1)
      (unitVec ℝ (e (Sum.inl j))) = unitVec ℝ (e (Sum.inl j)) := by
  ext i
  change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (matrixPadLeft e 1)
    (unitVec ℝ (e (Sum.inl j)))).ofLp i = (unitVec ℝ (e (Sum.inl j))).ofLp i
  simp only [Matrix.ofLp_toEuclideanCLM, unitVec, PiLp.ofLp_single, Matrix.mulVec_single_one,
    Matrix.col_apply, matrixPadLeft, coe_reindexRingEquiv, reindex_apply, submatrix_apply,
    Equiv.symm_apply_apply]
  cases hq : e.symm i with
  | inl q =>
    have he : e (Sum.inl q) = i := by rw [← hq, e.apply_symm_apply]
    subst i
    simp [Matrix.one_apply, Pi.single_apply]
  | inr q =>
    have he : e (Sum.inr q) = i := by rw [← hq, e.apply_symm_apply]
    subst i
    simp

private theorem matrixPadLeft_one_unitVec_right {k r n : ℕ} (e : Fin k ⊕ Fin r ≃ Fin n)
    (j : Fin r) : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (matrixPadLeft e 1)
      (unitVec ℝ (e (Sum.inr j))) = 0 := by
  ext i
  change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (matrixPadLeft e 1)
    (unitVec ℝ (e (Sum.inr j)))).ofLp i = 0
  simp only [Matrix.ofLp_toEuclideanCLM, unitVec, PiLp.ofLp_single, Matrix.mulVec_single_one,
    Matrix.col_apply, matrixPadLeft, coe_reindexRingEquiv, reindex_apply, submatrix_apply,
    Equiv.symm_apply_apply]
  cases e.symm i <;> simp

theorem matrixPadLeft_one_toEuclideanCLM {k r n : ℕ} (e : Fin k ⊕ Fin r ≃ Fin n) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (matrixPadLeft e 1) =
      (Submodule.span ℝ (Set.range fun j : Fin k => unitVec ℝ (e (Sum.inl j)))).starProjection := by
  let V := Submodule.span ℝ (Set.range fun j : Fin k => unitVec ℝ (e (Sum.inl j)))
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
  intro i
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (matrixPadLeft e 1) (unitVec ℝ i) =
    V.starProjection (unitVec ℝ i)
  cases hj : e.symm i with
  | inl j =>
    have he : e (Sum.inl j) = i := by rw [← hj, e.apply_symm_apply]
    rw [← he, matrixPadLeft_one_unitVec_left]
    have hjV : unitVec ℝ (e (Sum.inl j)) ∈ V := Submodule.subset_span (Set.mem_range_self j)
    exact ((V.starProjection_eq_self_iff).mpr hjV).symm
  | inr j =>
    have he : e (Sum.inr j) = i := by rw [← hj, e.apply_symm_apply]
    rw [← he, matrixPadLeft_one_unitVec_right]
    have hle : V ≤ (ℝ ∙ unitVec ℝ (e (Sum.inr j)))ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨q, rfl⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      simp [unitVec, EuclideanSpace.inner_single_left]
    have horth : unitVec ℝ (e (Sum.inr j)) ∈ Vᗮ := by
      apply Submodule.orthogonal_le hle
      rw [Submodule.orthogonal_orthogonal]
      exact Submodule.mem_span_singleton_self _
    exact ((V.starProjection_apply_eq_zero_iff).mpr horth).symm

/-- The projection onto the selected Haar columns is conjugate to the padded identity. -/
theorem submoduleProjectionMatrix_span_orthogonalFramesAct {k r n : ℕ}
    (e : Fin k ⊕ Fin r ≃ Fin n) (u : OrthogonalFrame n) :
    submoduleProjectionMatrix (Submodule.span ℝ (Set.range
      (orthogonalFramesAct u (fun j : Fin k => unitVec ℝ (e (Sum.inl j)))))) =
      u.val * matrixPadLeft e 1 * star u.val := by
  let T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  let f := orthogonalFrameAction u
  let V := Submodule.span ℝ (Set.range fun j : Fin k => unitVec ℝ (e (Sum.inl j)))
  have hspan : V.map (f.toLinearEquiv : _ →ₗ[ℝ] _) =
      Submodule.span ℝ (Set.range (orthogonalFramesAct u (fun j : Fin k => unitVec ℝ (e (Sum.inl j))))) := by
    dsimp only [V]
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hstar (x : Hilb ℝ n) : T (star u.val) x = f.symm x := by
    rw [show star u.val = (u⁻¹).val from rfl]
    change orthogonalFrameAction u⁻¹ x = f.symm x
    rw [map_inv]
    rfl
  apply T.injective
  change T (submoduleProjectionMatrix _) = T (u.val * matrixPadLeft e 1 * star u.val)
  rw [show T (submoduleProjectionMatrix _) = _ from toEuclideanCLM_submoduleProjectionMatrix _,
    map_mul, map_mul]
  apply ContinuousLinearMap.ext
  intro x
  change (Submodule.span ℝ (Set.range
    (orthogonalFramesAct u (fun j : Fin k => unitVec ℝ (e (Sum.inl j)))))).starProjection x =
    f (T (matrixPadLeft e 1) (T (star u.val) x))
  rw [hstar, show T (matrixPadLeft e 1) = V.starProjection from matrixPadLeft_one_toEuclideanCLM e]
  rw [← hspan, Submodule.starProjection_map_apply]

theorem tendsto_measure_bad_sparseColumnProjectionUpper_of_haar_gram {m : ℕ}
    (hm : 0 < m) (Q : Submodule ℝ (Hilb ℝ m)) {k r N : ℕ → ℕ}
    (e : ∀ n, Fin (k n) ⊕ Fin (r n) ≃ Fin (N n)) {σ α₀ ξ : ℝ}
    (α : ℕ → ℝ) (hα : ∀ᶠ n in atTop, α n ≤ α₀)
    (hGram : ∀ D : Matrix (Fin m) (Fin m) ℝ, ‖frobeniusEncode D‖ ^ 2 ≤ 2 →
      Tendsto (fun n => orthogonalHaar (N n) {u | ¬ CenteredSparseProjectionGramBound
        (u.val * matrixPadLeft (e n) 1 * star u.val) (submoduleProjectionMatrix Q) D σ (α n) ξ})
          atTop (𝓝 0)) :
    Tendsto (fun n => orthogonalHaar (N n) {u | ¬ SparseColumnProjectionUpper
      (Submodule.span ℝ (Set.range (orthogonalFramesAct u
        (fun j : Fin (k n) => unitVec ℝ (e n (Sum.inl j)))))) Q σ α₀ ξ}) atTop (𝓝 0) := by
  let V (n : ℕ) (u : OrthogonalFrame (N n)) := Submodule.span ℝ (Set.range (orthogonalFramesAct u
    (fun j : Fin (k n) => unitVec ℝ (e n (Sum.inl j)))))
  let U (n : ℕ) (u : OrthogonalFrame (N n)) := u.val * matrixPadLeft (e n) 1 * star u.val
  apply tendsto_measure_bad_sparseColumnProjectionUpper_of_centered Q
    (fun n => orthogonalHaar (N n)) V α hα
  have h (n : ℕ) (u : OrthogonalFrame (N n)) : submoduleProjectionMatrix (V n u) = U n u :=
    submoduleProjectionMatrix_span_orthogonalFramesAct (e n) u
  simpa only [h] using tendsto_measure_bad_centeredSparseProjectionBound_of_gram hm
    (submoduleProjectionMatrix Q) (fun n => orthogonalHaar (N n)) U α hGram

end ScalarPlusNuclear.Proofs
