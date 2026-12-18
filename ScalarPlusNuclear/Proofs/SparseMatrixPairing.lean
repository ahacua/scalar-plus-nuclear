import ScalarPlusNuclear.Proofs.MatrixEuclideanOperators

noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

/-- The Frobenius pairing with a column-sparse matrix is controlled by fourth
powers of the other matrix. This bound retains the separate scales of the
columns. -/
theorem sparse_matrix_inner_le_of_column_card {n m s : ℕ} (Y E : EuclideanMatrix n m)
    (hs : ∀ j : Fin m, (Finset.univ.filter (fun i => E (i, j) ≠ 0)).card ≤ s) :
    |⟪Y, E⟫_ℝ| ≤ ‖E‖ * Real.sqrt (Real.sqrt (s : ℝ) *
      ∑ j : Fin m, Real.sqrt (∑ i : Fin n, Y (i, j) ^ 4)) := by
  classical
  let S (j : Fin m) := Finset.univ.filter (fun i => E (i, j) ≠ 0)
  let a (j : Fin m) := ‖euclideanColumn E j‖
  let b (j : Fin m) := Real.sqrt (∑ i ∈ S j, (Y (i, j)) ^ 2)
  have hb (j : Fin m) : b j ^ 2 = ∑ i ∈ S j, (Y (i, j)) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have ha (j : Fin m) : a j ^ 2 = ∑ i : Fin n, (E (i, j)) ^ 2 := by
    simp [a, euclideanColumn, EuclideanSpace.real_norm_sq_eq]
  have hsum (j : Fin m) :
      (∑ i : Fin n, Y (i, j) * E (i, j)) = ∑ i ∈ S j, Y (i, j) * E (i, j) := by
    symm
    simp only [S, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : E (i, j) = 0 <;> simp [h]
  have hcol (j : Fin m) : |∑ i : Fin n, Y (i, j) * E (i, j)| ≤ a j * b j := by
    rw [hsum]
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [sq_abs, mul_pow, ha, hb]
    refine (Finset.sum_mul_sq_le_sq_mul_sq (S j) (fun i => Y (i, j))
      (fun i => E (i, j))).trans ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hmoment (j : Fin m) : b j ^ 2 ≤
      Real.sqrt (s : ℝ) * Real.sqrt (∑ i : Fin n, Y (i, j) ^ 4) := by
    rw [hb]
    have hc := Real.sum_mul_le_sqrt_mul_sqrt (S j) (fun _ : Fin n => (1 : ℝ))
      (fun i => Y (i, j) ^ 2)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← pow_mul, show 2 * 2 = (4 : ℕ) by decide] at hc
    have hcard : (S j).card ≤ s := hs j
    have hp (i : Fin n) : 0 ≤ Y (i, j) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
      exact sq_nonneg _
    exact hc.trans (mul_le_mul
      (Real.sqrt_le_sqrt (by exact_mod_cast hcard))
      (Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => hp i)))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hinner : ⟪Y, E⟫_ℝ = ∑ j : Fin m, ∑ i : Fin n, Y (i, j) * E (i, j) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hinner]
  calc
    _ ≤ ∑ j, |∑ i : Fin n, Y (i, j) * E (i, j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, a j * b j := Finset.sum_le_sum fun j _ => hcol j
    _ ≤ Real.sqrt (∑ j, a j ^ 2) * Real.sqrt (∑ j, b j ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = ‖E‖ * Real.sqrt (∑ j, b j ^ 2) := by
      rw [← euclideanMatrix_norm_sq_columns E, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ _ := by
      gcongr
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hmoment j

end ScalarPlusNuclear.Proofs
