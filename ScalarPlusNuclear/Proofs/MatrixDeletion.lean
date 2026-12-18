import ScalarPlusNuclear.Proofs.MatrixMasks
import ScalarPlusNuclear.Proofs.SparseMatrixTruncation

noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {n m : ℕ}

@[simp] theorem matrixOnColumns_apply (P : Hilb ℝ n →L[ℝ] Hilb ℝ n)
    (A : EuclideanMatrix n m) (i : Fin n) (j : Fin m) :
    matrixOnColumns P A (i, j) = P (euclideanColumn A j) i := rfl

@[simp] theorem matrixOnRows_apply (Q : Hilb ℝ m →L[ℝ] Hilb ℝ m)
    (A : EuclideanMatrix n m) (i : Fin n) (j : Fin m) :
    matrixOnRows Q A (i, j) = Q (euclideanRow A i) j := rfl

@[simp] theorem euclideanRow_matrixOnRows (Q : Hilb ℝ m →L[ℝ] Hilb ℝ m)
    (A : EuclideanMatrix n m) (i : Fin n) :
    euclideanRow (matrixOnRows Q A) i = Q (euclideanRow A i) := rfl

theorem linearOperator_sum_coords {n : ℕ} (P : Hilb ℝ n →L[ℝ] Hilb ℝ n)
    (x : Hilb ℝ n) (i : Fin n) : P x i = ∑ j, x j * P (unitVec ℝ j) i := by
  nth_rw 1 [← euclidean_sum_unitVec x]
  simp [map_sum, Finset.sum_apply]

theorem euclideanColumn_matrixOnRows (Q : Hilb ℝ m →L[ℝ] Hilb ℝ m)
    (A : EuclideanMatrix n m) (j : Fin m) :
    euclideanColumn (matrixOnRows Q A) j =
      ∑ k, Q (unitVec ℝ k) j • euclideanColumn A k := by
  ext i
  change Q (euclideanRow A i) j = _
  rw [linearOperator_sum_coords]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, euclideanColumn, euclideanRow, WithLp.ofLp_toLp]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem euclideanRow_matrixOnColumns (P : Hilb ℝ n →L[ℝ] Hilb ℝ n)
    (A : EuclideanMatrix n m) (i : Fin n) :
    euclideanRow (matrixOnColumns P A) i =
      ∑ k, P (unitVec ℝ k) i • euclideanRow A k := by
  ext j
  change P (euclideanColumn A j) i = _
  rw [linearOperator_sum_coords]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, euclideanColumn, euclideanRow, WithLp.ofLp_toLp]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem matrixOnColumns_matrixOnRows (P : Hilb ℝ n →L[ℝ] Hilb ℝ n) (Q : Hilb ℝ m →L[ℝ] Hilb ℝ m)
    (A : EuclideanMatrix n m) :
    matrixOnColumns P (matrixOnRows Q A) = matrixOnRows Q (matrixOnColumns P A) := by
  ext p
  obtain ⟨i, j⟩ := p
  simp only [matrixOnColumns_apply, matrixOnRows_apply, euclideanColumn_matrixOnRows, map_sum,
    map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [linearOperator_sum_coords Q]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

def maskMatrix (s : Finset (Fin n)) (t : Finset (Fin m))
    (A : EuclideanMatrix n m) : EuclideanMatrix n m :=
  matrixOnRows (euclideanMask t) (matrixOnColumns (euclideanMask s) A)

@[simp] theorem maskMatrix_apply (s : Finset (Fin n)) (t : Finset (Fin m))
    (A : EuclideanMatrix n m) (i : Fin n) (j : Fin m) :
    maskMatrix s t A (i, j) = if i ∈ s ∧ j ∈ t then A (i, j) else 0 := by
  change (if j ∈ t then euclideanMask s (euclideanColumn A j) i else 0) = _
  rw [euclideanMask_apply]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ t <;> simp [hi, hj, euclideanColumn]

theorem maskMatrix_norm_le (s : Finset (Fin n)) (t : Finset (Fin m)) (A : EuclideanMatrix n m) :
    ‖maskMatrix s t A‖ ≤ ‖A‖ := by
  have hs : ‖matrixOnColumns (m := m) (euclideanMask s)‖ ≤ 1 :=
    (matrixOnColumns_norm_le _).trans (euclideanMask_norm_le _)
  have ht : ‖matrixOnRows (n := n) (euclideanMask t)‖ ≤ 1 :=
    (matrixOnRows_norm_le _).trans (euclideanMask_norm_le _)
  exact ((matrixOnRows _).le_of_opNorm_le ht _).trans
    (by simpa using (matrixOnColumns _).le_of_opNorm_le hs A)

theorem maskMatrix_columns_mem (s : Finset (Fin n)) (t : Finset (Fin m))
    (A : EuclideanMatrix n m) (V : Submodule ℝ (Hilb ℝ n))
    (h : ∀ j, euclideanColumn A j ∈ V) (j : Fin m) :
    euclideanColumn (maskMatrix s t A) j ∈ maskedSubmodule s V := by
  by_cases hj : j ∈ t
  · have he : euclideanColumn (maskMatrix s t A) j = euclideanMask s (euclideanColumn A j) := by
      ext i
      simp [hj, euclideanColumn]
    rw [he]
    exact Submodule.mem_map_of_mem (h j)
  · have he : euclideanColumn (maskMatrix s t A) j = 0 := by
      ext i
      simp [hj, euclideanColumn]
    rw [he]
    exact (maskedSubmodule s V).zero_mem

theorem maskMatrix_rows_mem (s : Finset (Fin n)) (t : Finset (Fin m))
    (A : EuclideanMatrix n m) (W : Submodule ℝ (Hilb ℝ m))
    (h : ∀ i, euclideanRow A i ∈ W) (i : Fin n) :
    euclideanRow (maskMatrix s t A) i ∈ maskedSubmodule t W := by
  by_cases hi : i ∈ s
  · have he : euclideanRow (maskMatrix s t A) i = euclideanMask t (euclideanRow A i) := by
      ext j
      simp [hi, euclideanRow]
    rw [he]
    exact Submodule.mem_map_of_mem (h i)
  · have he : euclideanRow (maskMatrix s t A) i = 0 := by
      ext j
      simp [hi, euclideanRow]
    rw [he]
    exact (maskedSubmodule t W).zero_mem

def doubleOrthogonalResidual (s : Finset (Fin n)) (t : Finset (Fin m))
    (V : Submodule ℝ (Hilb ℝ n)) (W : Submodule ℝ (Hilb ℝ m)) :
    EuclideanMatrix n m →L[ℝ] EuclideanMatrix n m :=
  (matrixOnColumns (maskedSubmodule s V)ᗮ.starProjection).comp
    (matrixOnRows (maskedSubmodule t W)ᗮ.starProjection)

/-- A sparse lower bound uniform over retained coordinates, represented by
matrices padded by zero in the deleted coordinates. -/
def DeletionSparseLower (V : Submodule ℝ (Hilb ℝ n)) (W : Submodule ℝ (Hilb ℝ m))
    (β δ γ : ℝ) : Prop :=
  ∀ (s : Finset (Fin n)) (t : Finset (Fin m)),
    (1 - β) * (n : ℝ) ≤ (s.card : ℝ) → (1 - β) * (m : ℝ) ≤ (t.card : ℝ) →
    ∀ A : EuclideanMatrix n m,
      (∀ i j, A (i, j) ≠ 0 → i ∈ s ∧ j ∈ t) →
      (∀ i, (((t.filter fun j => A (i, j) ≠ 0).card : ℕ) : ℝ) ≤ δ * t.card) →
      (∀ j, (((s.filter fun i => A (i, j) ≠ 0).card : ℕ) : ℝ) ≤ δ * s.card) →
      γ * ‖A‖ ≤ ‖doubleOrthogonalResidual s t V W A‖

theorem doubleOrthogonalResidual_norm_le (s : Finset (Fin n)) (t : Finset (Fin m))
    (V : Submodule ℝ (Hilb ℝ n)) (W : Submodule ℝ (Hilb ℝ m)) :
    ‖doubleOrthogonalResidual s t V W‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hP := (matrixOnColumns_norm_le (m := m)
    ((maskedSubmodule s V)ᗮ.starProjection)).trans (Submodule.starProjection_norm_le _)
  have hQ := (matrixOnRows_norm_le (n := n)
    ((maskedSubmodule t W)ᗮ.starProjection)).trans (Submodule.starProjection_norm_le _)
  simpa only [one_mul] using mul_le_mul hP hQ (norm_nonneg _) zero_le_one

theorem doubleOrthogonalResidual_column_zero (s : Finset (Fin n)) (t : Finset (Fin m))
    (V : Submodule ℝ (Hilb ℝ n)) (W : Submodule ℝ (Hilb ℝ m))
    (A : EuclideanMatrix n m) (hA : ∀ j, euclideanColumn A j ∈ maskedSubmodule s V) :
    doubleOrthogonalResidual s t V W A = 0 := by
  change matrixOnColumns (maskedSubmodule s V)ᗮ.starProjection
    (matrixOnRows (maskedSubmodule t W)ᗮ.starProjection A) = 0
  rw [matrixOnColumns_matrixOnRows]
  suffices matrixOnColumns (maskedSubmodule s V)ᗮ.starProjection A = 0 by rw [this, map_zero]
  ext ⟨i, j⟩
  have hz : (maskedSubmodule s V)ᗮ.starProjection (euclideanColumn A j) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact hA j
  rw [matrixOnColumns_apply, hz]
  rfl

theorem doubleOrthogonalResidual_row_zero (s : Finset (Fin n)) (t : Finset (Fin m))
    (V : Submodule ℝ (Hilb ℝ n)) (W : Submodule ℝ (Hilb ℝ m))
    (A : EuclideanMatrix n m) (hA : ∀ i, euclideanRow A i ∈ maskedSubmodule t W) :
    doubleOrthogonalResidual s t V W A = 0 := by
  suffices matrixOnRows (maskedSubmodule t W)ᗮ.starProjection A = 0 by
    simp [doubleOrthogonalResidual, this]
  ext ⟨i, j⟩
  have hz : (maskedSubmodule t W)ᗮ.starProjection (euclideanRow A i) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact hA i
  rw [matrixOnRows_apply, hz]
  rfl

theorem maskMatrix_sub (s : Finset (Fin n)) (t : Finset (Fin m))
    (A B : EuclideanMatrix n m) :
    maskMatrix s t (A - B) = maskMatrix s t A - maskMatrix s t B := by
  simp only [maskMatrix, map_sub]

theorem doubleOrthogonalResidual_masked_sub_zero
    (s : Finset (Fin n)) (t : Finset (Fin m))
    (V : Submodule ℝ (Hilb ℝ n)) (W : Submodule ℝ (Hilb ℝ m))
    (X Y : EuclideanMatrix n m) (hX : ∀ j, euclideanColumn X j ∈ V)
    (hY : ∀ i, euclideanRow Y i ∈ W) :
    doubleOrthogonalResidual s t V W (maskMatrix s t (X - Y)) = 0 := by
  rw [maskMatrix_sub, map_sub,
    doubleOrthogonalResidual_column_zero s t V W _ (maskMatrix_columns_mem s t X V hX),
    doubleOrthogonalResidual_row_zero s t V W _ (maskMatrix_rows_mem s t Y W hY), sub_zero]

end ScalarPlusNuclear.Proofs
