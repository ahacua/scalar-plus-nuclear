import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section

namespace ScalarPlusNuclear.Proofs

/-- Pointwise norm domination gives a factorization through the entire Hilbert
space, with the same bound on the second factor. -/
theorem exists_factor_through_hilbert_of_norm_le {E H F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] H) (S : E →L[ℝ] F) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ x, ‖S x‖ ≤ C * ‖A x‖) :
    ∃ V : H →L[ℝ] F, ‖V‖ ≤ C ∧ V.comp A = S := by
  let K := (LinearMap.range A.toLinearMap).topologicalClosure
  let : CompleteSpace K := inferInstanceAs
    (CompleteSpace (LinearMap.range A.toLinearMap).topologicalClosure)
  let A₀ := A.codRestrict K (fun x => Submodule.le_topologicalClosure _
    (LinearMap.mem_range_self A.toLinearMap x))
  have hDense : DenseRange A₀.toLinearMap := by
    intro z
    rw [closure_subtype, ← Set.range_comp]
    change (z : H) ∈ closure (Set.range A)
    exact z.property
  let V₀ := S.toLinearMap.extendOfNorm A₀.toLinearMap
  have hV₀ : ‖V₀‖ ≤ C := LinearMap.opNorm_extendOfNorm_le hDense hC hdom
  refine ⟨V₀.comp K.orthogonalProjectionOnto, ?_, ?_⟩
  · exact ((V₀.opNorm_comp_le _).trans
      (mul_le_of_le_one_right (norm_nonneg _) K.orthogonalProjectionOnto_norm_le)).trans hV₀
  · ext x
    change V₀ (K.orthogonalProjectionOnto ((A₀ x : K) : H)) = S x
    rw [K.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact LinearMap.extendOfNorm_eq hDense ⟨C, hdom⟩ x

end ScalarPlusNuclear.Proofs
