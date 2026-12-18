import ScalarPlusNuclear.Proofs.Blocks
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

namespace ScalarPlusNuclear.Proofs

abbrev EuclideanMatrix (n m : ℕ) := EuclideanSpace ℝ (Fin n × Fin m)

def euclideanColumn {n m : ℕ} (A : EuclideanMatrix n m) (j : Fin m) : Hilb ℝ n :=
  WithLp.toLp 2 (fun i => A (i, j))

def euclideanRow {n m : ℕ} (A : EuclideanMatrix n m) (i : Fin n) : Hilb ℝ m :=
  WithLp.toLp 2 (fun j => A (i, j))

theorem euclideanMatrix_norm_sq_columns {n m : ℕ} (A : EuclideanMatrix n m) :
    ‖A‖ ^ 2 = ∑ j, ‖euclideanColumn A j‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, euclideanColumn, WithLp.ofLp_toLp]
  exact Finset.sum_comm

private def columnLinearMap {n m : ℕ} (T : Hilb ℝ n →L[ℝ] Hilb ℝ n) :
    EuclideanMatrix n m →ₗ[ℝ] EuclideanMatrix n m where
  toFun A := WithLp.toLp 2 (fun p => T (euclideanColumn A p.2) p.1)
  map_add' A B := by
    ext p
    have h : euclideanColumn (A + B) p.2 = euclideanColumn A p.2 + euclideanColumn B p.2 := rfl
    change T (euclideanColumn (A + B) p.2) p.1 = _
    rw [h, map_add]
    rfl
  map_smul' c A := by
    ext p
    have h : euclideanColumn (c • A) p.2 = c • euclideanColumn A p.2 := rfl
    change T (euclideanColumn (c • A) p.2) p.1 = _
    rw [h, map_smul]
    rfl

private theorem columnLinearMap_norm {n m : ℕ} (T : Hilb ℝ n →L[ℝ] Hilb ℝ n)
    (A : EuclideanMatrix n m) : ‖columnLinearMap T A‖ ≤ ‖T‖ * ‖A‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [euclideanMatrix_norm_sq_columns, mul_pow, euclideanMatrix_norm_sq_columns A]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  change ‖T (euclideanColumn A j)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖euclideanColumn A j‖ ^ 2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2

def matrixOnColumns {n m : ℕ} (T : Hilb ℝ n →L[ℝ] Hilb ℝ n) :
    EuclideanMatrix n m →L[ℝ] EuclideanMatrix n m :=
  (columnLinearMap T).mkContinuous ‖T‖ (columnLinearMap_norm T)

@[simp] theorem euclideanColumn_matrixOnColumns {n m : ℕ}
    (T : Hilb ℝ n →L[ℝ] Hilb ℝ n) (A : EuclideanMatrix n m) (j : Fin m) :
    euclideanColumn (matrixOnColumns T A) j = T (euclideanColumn A j) := rfl

theorem matrixOnColumns_norm_le {n m : ℕ} (T : Hilb ℝ n →L[ℝ] Hilb ℝ n) :
    ‖matrixOnColumns (m := m) T‖ ≤ ‖T‖ :=
  (matrixOnColumns T).opNorm_le_bound (norm_nonneg _) (columnLinearMap_norm T)

def euclideanTranspose (n m : ℕ) : EuclideanMatrix n m ≃ₗᵢ[ℝ] EuclideanMatrix m n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.prodComm _ _)

def matrixOnRows {n m : ℕ} (T : Hilb ℝ m →L[ℝ] Hilb ℝ m) :
    EuclideanMatrix n m →L[ℝ] EuclideanMatrix n m :=
  (euclideanTranspose n m).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((matrixOnColumns T).comp (euclideanTranspose n m).toLinearIsometry.toContinuousLinearMap)

theorem matrixOnRows_norm_le {n m : ℕ} (T : Hilb ℝ m →L[ℝ] Hilb ℝ m) :
    ‖matrixOnRows (n := n) T‖ ≤ ‖T‖ := by
  refine (matrixOnRows T).opNorm_le_bound (norm_nonneg _) fun A => ?_
  change ‖(euclideanTranspose n m).symm (matrixOnColumns T ((euclideanTranspose n m) A))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact ((matrixOnColumns T).le_of_opNorm_le (matrixOnColumns_norm_le T) _).trans_eq
    (congrArg (‖T‖ * ·) ((euclideanTranspose n m).norm_map A))

end ScalarPlusNuclear.Proofs
