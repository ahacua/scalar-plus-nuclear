import ScalarPlusNuclear.Proofs.MatrixEuclideanOperators
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

private theorem projection_inter_lift {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (V S : Submodule ℝ H) (x : H) :
    ∃ b ∈ Sᗮ, Vᗮ.starProjection (x + b) = (Vᗮ ⊓ S).starProjection x := by
  let y := (Vᗮ ⊓ S).starProjection x
  have hy : y ∈ Vᗮ ⊓ S := Submodule.starProjection_apply_mem _ _
  have h : x - y ∈ (Vᗮ ⊓ S)ᗮ := Submodule.sub_starProjection_mem_orthogonal _
  rw [← S.orthogonal_orthogonal, Submodule.inf_orthogonal, Submodule.orthogonal_orthogonal] at h
  obtain ⟨v, hv, b, hb, he⟩ := Submodule.mem_sup.mp h
  refine ⟨-b, Sᗮ.neg_mem hb, ?_⟩
  have hxy : x + -b = y + v := by
    calc
      x + -b = (x - y) + y + -b := by abel
      _ = y + v := by rw [← he]; abel
  have hv0 : Vᗮ.starProjection v = 0 :=
    (Vᗮ.starProjection_apply_eq_zero_iff).mpr (by simpa using hv)
  rw [hxy, map_add, Submodule.starProjection_eq_self_iff.mpr hy.1,
    hv0, add_zero]

private theorem column_on_columns {n m : ℕ} (T : Hilb ℝ n →L[ℝ] Hilb ℝ n)
    (A : EuclideanMatrix n m) (j : Fin m) :
    euclideanColumn (matrixOnColumns T A) j = T (euclideanColumn A j) := by
  ext i
  rfl

private theorem row_on_rows {n m : ℕ} (T : Hilb ℝ m →L[ℝ] Hilb ℝ m)
    (A : EuclideanMatrix n m) (i : Fin n) :
    euclideanRow (matrixOnRows T A) i = T (euclideanRow A i) := by
  ext j
  rfl

private theorem column_on_rows {n m : ℕ} (T : Hilb ℝ m →L[ℝ] Hilb ℝ m)
    (A : EuclideanMatrix n m) (j : Fin m) :
    euclideanColumn (matrixOnRows T A) j =
      ∑ k : Fin m, (T (unitVec ℝ k) j) • euclideanColumn A k := by
  ext i
  change (matrixOnRows T A) (i,j) = _
  have h := congrArg (fun x : Hilb ℝ m => T x j) (euclidean_sum_unitVec (euclideanRow A i))
  rw [← show euclideanRow (matrixOnRows T A) i j = (matrixOnRows T A) (i,j) from rfl,
    row_on_rows, ← h]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem on_columns_rows_comm {n m : ℕ} (P : Hilb ℝ n →L[ℝ] Hilb ℝ n)
    (Q : Hilb ℝ m →L[ℝ] Hilb ℝ m) (A : EuclideanMatrix n m) :
    matrixOnColumns P (matrixOnRows Q A) = matrixOnRows Q (matrixOnColumns P A) := by
  ext ⟨i,j⟩
  change euclideanColumn (matrixOnColumns P (matrixOnRows Q A)) j i =
    euclideanColumn (matrixOnRows Q (matrixOnColumns P A)) j i
  rw [column_on_columns, column_on_rows, column_on_rows, map_sum]
  simp only [map_smul, column_on_columns]

private theorem on_rows_mem {n m : ℕ} (Q : Hilb ℝ m →L[ℝ] Hilb ℝ m)
    (S : Submodule ℝ (Hilb ℝ n)) (A : EuclideanMatrix n m)
    (h : ∀ j, euclideanColumn A j ∈ S) (j : Fin m) :
    euclideanColumn (matrixOnRows Q A) j ∈ S := by
  rw [column_on_rows]
  exact Submodule.sum_mem _ fun k _ => S.smul_mem _ (h k)

private theorem matrix_norm_sq_decomposition {n m : ℕ} (V : Submodule ℝ (Hilb ℝ n))
    (A : EuclideanMatrix n m) :
    ‖A‖ ^ 2 = ‖matrixOnColumns V.starProjection A‖ ^ 2 +
      ‖matrixOnColumns Vᗮ.starProjection A‖ ^ 2 := by
  simp only [euclideanMatrix_norm_sq_columns, column_on_columns, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => V.norm_sq_eq_add_norm_sq_starProjection _

private theorem matrix_norm_sq_add_of_columns {n m : ℕ} (S : Submodule ℝ (Hilb ℝ n))
    (A B : EuclideanMatrix n m) (hA : ∀ j, euclideanColumn A j ∈ S)
    (hB : ∀ j, euclideanColumn B j ∈ Sᗮ) :
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  simp only [euclideanMatrix_norm_sq_columns, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change ‖euclideanColumn A j + euclideanColumn B j‖ ^ 2 = _
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real
    ((Submodule.mem_orthogonal _ _).mp (hB j) _ (hA j))

/-- A sparse projection bound on the whole space yields a lower bound on the
orthogonal complement of the restricted subspace. The hypothesis applies to
perturbations supported on deleted rows. -/
theorem sparseProjection_deletion_sq_lower {n m : ℕ}
    (V S : Submodule ℝ (Hilb ℝ n)) (W : Submodule ℝ (Hilb ℝ m))
    (E : EuclideanMatrix n m) (hE : ∀ j, euclideanColumn E j ∈ S)
    {α ξ : ℝ} (hξ : ξ ≤ 1 - α)
    (hgood : ∀ B : EuclideanMatrix n m, (∀ j, euclideanColumn B j ∈ Sᗮ) →
      ‖matrixOnColumns V.starProjection (matrixOnRows W.starProjection (E + B))‖ ^ 2 ≤
        α * ‖matrixOnRows W.starProjection (E + B)‖ ^ 2 + ξ * ‖E + B‖ ^ 2) :
    (1 - α) * ‖matrixOnRows W.starProjection E‖ ^ 2 - ξ * ‖E‖ ^ 2 ≤
      ‖matrixOnColumns (Vᗮ ⊓ S).starProjection (matrixOnRows W.starProjection E)‖ ^ 2 := by
  classical
  let Q := matrixOnRows (n := n) W.starProjection
  let A := Q E
  have hA : ∀ j, euclideanColumn A j ∈ S := on_rows_mem _ _ _ hE
  let L := matrixOnColumns (m := m) (Vᗮ ⊓ S).starProjection
  let T := matrixOnColumns (m := m) Vᗮ.starProjection
  choose b hb hproj using fun j : Fin m => projection_inter_lift V S (euclideanColumn A j)
  let B₀ : EuclideanMatrix n m := WithLp.toLp 2 fun p => b p.2 p.1
  have hb₀ (j : Fin m) : euclideanColumn B₀ j ∈ Sᗮ := hb j
  have hcorr₀ : T (A + B₀) = L A := by
    ext ⟨i,j⟩
    exact congrArg (fun x : Hilb ℝ n => x i) (hproj j)
  let B := Q B₀
  have hb' (j : Fin m) : euclideanColumn B j ∈ Sᗮ := on_rows_mem _ _ _ hb₀ j
  have hQA : Q A = A := by
    ext ⟨i,j⟩
    change euclideanRow (matrixOnRows W.starProjection (Q E)) i j = euclideanRow (Q E) i j
    rw [row_on_rows]
    exact congrArg (fun x : Hilb ℝ m => x j) (Submodule.starProjection_eq_self_iff.mpr (by
      change euclideanRow (matrixOnRows W.starProjection E) i ∈ W
      rw [row_on_rows]
      exact Submodule.starProjection_apply_mem _ _))
  have hQB : Q B = B := by
    ext ⟨i,j⟩
    change euclideanRow (matrixOnRows W.starProjection (Q B₀)) i j = euclideanRow (Q B₀) i j
    rw [row_on_rows]
    exact congrArg (fun x : Hilb ℝ m => x j) (Submodule.starProjection_eq_self_iff.mpr (by
      change euclideanRow (matrixOnRows W.starProjection B₀) i ∈ W
      rw [row_on_rows]
      exact Submodule.starProjection_apply_mem _ _))
  have hT : T (A + B) = L A := by
    have hcomm (D : EuclideanMatrix n m) : T (Q D) = Q (T D) := on_columns_rows_comm _ _ _
    have hcomm' (D : EuclideanMatrix n m) : L (Q D) = Q (L D) := on_columns_rows_comm _ _ _
    have h := hcomm (A + B₀)
    rw [hcorr₀, ← hcomm', hQA, map_add, hQA] at h
    exact h
  have h := hgood B hb'
  change ‖matrixOnColumns V.starProjection (Q (E + B))‖ ^ 2 ≤
    α * ‖Q (E + B)‖ ^ 2 + ξ * ‖E + B‖ ^ 2 at h
  rw [map_add, hQB] at h
  have hpy := matrix_norm_sq_decomposition V (A + B)
  change _ = _ + ‖T (A + B)‖ ^ 2 at hpy
  rw [hT] at hpy
  rw [matrix_norm_sq_add_of_columns S A B hA hb'] at hpy h
  rw [matrix_norm_sq_add_of_columns S E B hE hb'] at h
  change (1 - α) * ‖A‖ ^ 2 - ξ * ‖E‖ ^ 2 ≤ ‖L A‖ ^ 2
  nlinarith [mul_nonneg (show 0 ≤ 1 - α - ξ by linarith) (sq_nonneg ‖B‖)]

end ScalarPlusNuclear.Proofs
