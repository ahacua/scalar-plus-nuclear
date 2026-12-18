import ScalarPlusNuclear.Proofs.MatrixEuclideanOperators
import ScalarPlusNuclear.Proofs.GaussianKashinNet

noncomputable section

open MeasureTheory ProbabilityTheory

namespace ScalarPlusNuclear.Proofs

theorem euclideanColumn_injective {n m : ℕ} :
    Function.Injective (fun A : EuclideanMatrix n m => euclideanColumn A) := by
  intro A B h
  ext p
  exact congrArg (fun X : Fin m → Hilb ℝ n => X p.2 p.1) h

/-- Applying an ambient isometry to all columns is an isometry for the Frobenius norm. -/
def matrixRotateColumns {n m : ℕ} (Q : Hilb ℝ n ≃ₗᵢ[ℝ] Hilb ℝ n) :
    EuclideanMatrix n m ≃ₗᵢ[ℝ] EuclideanMatrix n m where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (f := (matrixOnColumns Q.toContinuousLinearEquiv.toContinuousLinearMap).toLinearMap)
    (g := (matrixOnColumns Q.symm.toContinuousLinearEquiv.toContinuousLinearMap).toLinearMap)
    (by
      apply LinearMap.ext
      intro A
      apply euclideanColumn_injective
      funext j
      change Q (Q.symm (euclideanColumn A j)) = _
      exact Q.apply_symm_apply _)
    (by
      apply LinearMap.ext
      intro A
      apply euclideanColumn_injective
      funext j
      change Q.symm (Q (euclideanColumn A j)) = _
      exact Q.symm_apply_apply _)
  norm_map' A := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖matrixOnColumns Q.toContinuousLinearEquiv.toContinuousLinearMap A‖ ^ 2 = ‖A‖ ^ 2
    rw [euclideanMatrix_norm_sq_columns, euclideanMatrix_norm_sq_columns A]
    simp only [euclideanColumn_matrixOnColumns, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.norm_map]

@[simp] theorem euclideanColumn_matrixRotateColumns {n m : ℕ}
    (Q : Hilb ℝ n ≃ₗᵢ[ℝ] Hilb ℝ n) (A : EuclideanMatrix n m) (j : Fin m) :
    euclideanColumn (matrixRotateColumns Q A) j = Q (euclideanColumn A j) := rfl

theorem stdGaussian_map_matrixRotateColumns {n m : ℕ} (Q : Hilb ℝ n ≃ₗᵢ[ℝ] Hilb ℝ n) :
    (stdGaussian (EuclideanMatrix n m)).map (matrixRotateColumns Q) =
      stdGaussian (EuclideanMatrix n m) :=
  stdGaussian_map (matrixRotateColumns Q)

theorem gaussianMatrixApply_eq_sum_columns {n m : ℕ}
    (A : EuclideanMatrix n m) (u : Hilb ℝ m) :
    gaussianMatrixApply A u = ∑ j, u j • euclideanColumn A j := by
  ext i
  rw [gaussianMatrixApply_eq_rowDot, gaussianRowDotMap_apply]
  simp [euclideanColumn, smul_eq_mul, mul_comm]

theorem gaussianMatrixApply_rotateColumns {n m : ℕ} (Q : Hilb ℝ n ≃ₗᵢ[ℝ] Hilb ℝ n)
    (A : EuclideanMatrix n m) (u : Hilb ℝ m) :
    gaussianMatrixApply (matrixRotateColumns Q A) u = Q (gaussianMatrixApply A u) := by
  rw [gaussianMatrixApply_eq_sum_columns, gaussianMatrixApply_eq_sum_columns, map_sum]
  simp only [euclideanColumn_matrixRotateColumns, map_smul]

end ScalarPlusNuclear.Proofs
