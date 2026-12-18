import ScalarPlusNuclear.Proofs.MatrixTrimmedResidual

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {n m : ℕ}

def columnNormSum (A : EuclideanMatrix n m) : ℝ :=
  ∑ j, ‖euclideanColumn A j‖

theorem columnNormSum_nonneg (A : EuclideanMatrix n m) : 0 ≤ columnNormSum A :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem columnNormSum_smul (a : ℝ) (A : EuclideanMatrix n m) :
    columnNormSum (a • A) = |a| * columnNormSum A := by
  rw [columnNormSum, columnNormSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ‖a • euclideanColumn A j‖ = _
  rw [norm_smul, Real.norm_eq_abs]

theorem sum_column_norm_restrict_le (s : Finset (Fin m)) (A : EuclideanMatrix n m) :
    (∑ j ∈ s, ‖euclideanColumn A j‖) ≤ Real.sqrt (s.card : ℝ) * ‖A‖ := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ => (1 : ℝ)) (fun j => ‖euclideanColumn A j‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  conv_rhs => rw [← Real.sqrt_sq (norm_nonneg A), euclideanMatrix_norm_sq_columns]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  exact fun _ _ _ => sq_nonneg _

theorem sum_abs_column_restrict_le (s : Finset (Fin m)) (A : EuclideanMatrix n m) :
    (∑ j ∈ s, ∑ i : Fin n, |A (i,j)|) ≤
      Real.sqrt (n : ℝ) * (Real.sqrt (s.card : ℝ) * ‖A‖) := by
  have hb (j : Fin m) : (∑ i : Fin n, |A (i,j)|) ≤ Real.sqrt (n : ℝ) * ‖euclideanColumn A j‖ := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin n => (1 : ℝ))
      (fun i => |A (i,j)|)
    simpa [one_mul, one_pow, Finset.card_univ, Nat.cast_mul, sq_abs,
      EuclideanSpace.norm_eq, euclideanColumn, Real.norm_eq_abs] using h
  calc
    _ ≤ ∑ j ∈ s, Real.sqrt (n : ℝ) * ‖euclideanColumn A j‖ :=
      Finset.sum_le_sum fun j _ => hb j
    _ = _ * (∑ j ∈ s, ‖euclideanColumn A j‖) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_column_norm_restrict_le s A) (Real.sqrt_nonneg _)

theorem euclideanMatrix_norm_sq_rows (A : EuclideanMatrix n m) :
    ‖A‖ ^ 2 = ∑ i, ‖euclideanRow A i‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, euclideanRow]

private def euclideanAbsVec {n : ℕ} (x : Hilb ℝ n) : Hilb ℝ n :=
  WithLp.toLp 2 (fun i => |x i|)

private theorem euclideanAbsVec_norm {n : ℕ} (x : Hilb ℝ n) :
    ‖euclideanAbsVec x‖ = ‖x‖ := by
  simp [euclideanAbsVec, EuclideanSpace.norm_eq, Real.norm_eq_abs]

private theorem row_abs_sum_eq (A : EuclideanMatrix n m) (i : Fin n) :
    (∑ j : Fin m, |A (i,j)|) = (∑ j, euclideanAbsVec (euclideanColumn A j)) i := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rfl

theorem euclideanKashin_norm_le_abs_sum {d : ℕ} (hd : 0 < d)
    (V : Submodule ℝ (Hilb ℝ d)) {c : ℝ} (hc : 0 < c)
    (hV : EuclideanKashin c V) {x : Hilb ℝ d} (hx : x ∈ V) :
    ‖x‖ ≤ (c * Real.sqrt (d : ℝ))⁻¹ * ∑ i, |x i| := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqrt : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd'
  have h := hV x hx
  rw [sqrt_meanPair_euclidean, meanL1, ← mul_div_assoc] at h
  have h' := (div_le_div_iff₀ hsqrt hd').mp h
  rw [← div_eq_inv_mul, le_div_iff₀ (mul_pos hc hsqrt)]
  apply le_of_mul_le_mul_right _ hsqrt
  have he : (‖x‖ * (c * Real.sqrt d)) * Real.sqrt d = (c * ‖x‖) * d := by
    calc
      _ = (c * ‖x‖) * (Real.sqrt d * Real.sqrt d) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hd'.le]
  rw [he]
  exact h'

theorem sum_deleted_column_norm_le (hn : 0 < n)
    (V : Submodule ℝ (Hilb ℝ n)) {κ : ℝ} (hκ : 0 < κ) (hV : EuclideanKashin κ V)
    (X Y : EuclideanMatrix n m) (hX : ∀ j, euclideanColumn X j ∈ V)
    (t : Finset (Fin m)) :
    (∑ j ∈ tᶜ, ‖euclideanColumn X j‖) ≤ (κ * Real.sqrt (n : ℝ))⁻¹ *
      (matrixAbsSum (X - Y) + Real.sqrt (n : ℝ) * (Real.sqrt ((tᶜ).card : ℝ) * ‖Y‖)) := by
  have hκn : 0 ≤ (κ * Real.sqrt (n : ℝ))⁻¹ :=
    inv_nonneg.mpr (mul_nonneg hκ.le (Real.sqrt_nonneg _))
  calc
    _ ≤ (κ * Real.sqrt (n : ℝ))⁻¹ * (∑ j ∈ tᶜ, ∑ i, |X (i,j)|) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => euclideanKashin_norm_le_abs_sum hn V hκ hV (hX j)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hκn
      have he : (∑ j ∈ tᶜ, ∑ i : Fin n, |(X - Y) (i,j)|) ≤ matrixAbsSum (X - Y) := by
        have hh : matrixAbsSum (X - Y) = (∑ j : Fin m, ∑ i : Fin n, |(X - Y) (i,j)|) :=
          Finset.sum_comm
        rw [hh]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
          Finset.sum_nonneg fun i _ => abs_nonneg _
      refine le_trans (?_ : _ ≤ (∑ j ∈ tᶜ, ∑ i : Fin n, |(X - Y) (i, j)|) +
        (∑ j ∈ tᶜ, ∑ i : Fin n, |Y (i, j)|)) (add_le_add he (sum_abs_column_restrict_le tᶜ Y))
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro i _
      change |X (i,j)| ≤ |X (i,j) - Y (i,j)| + |Y (i,j)|
      simpa only [sub_add_cancel] using abs_add_le (X (i,j) - Y (i,j)) (Y (i,j))

/-- A rowwise ℓ₁ comparison and the target Kashin bound control the
Frobenius norm of the row corrections by the original column cost. -/
theorem norm_le_columnNormSum_of_rows (hm : 0 < m)
    (W : Submodule ℝ (Hilb ℝ m)) {c : ℝ} (hc : 0 < c) (hW : EuclideanKashin c W)
    (X Y : EuclideanMatrix n m) (hY : ∀ i, euclideanRow Y i ∈ W)
    (hdiff : ∀ i : Fin n, (∑ j : Fin m, |X (i,j) - Y (i,j)|) ≤ ∑ j : Fin m, |X (i,j)|) :
    ‖Y‖ ≤ (2 / (c * Real.sqrt m)) * columnNormSum X := by
  let C := 2 / (c * Real.sqrt (m : ℝ))
  have hmpos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hrow (i : Fin n) : ‖euclideanRow Y i‖ ≤ C * (∑ j : Fin m, |X (i,j)|) := by
    have h := hW _ (hY i)
    rw [sqrt_meanPair_euclidean, meanL1] at h
    change c * (‖euclideanRow Y i‖ / Real.sqrt m) ≤ (∑ j : Fin m, |Y (i,j)|) / m at h
    have hsum : (∑ j : Fin m, |Y (i,j)|) ≤ 2 * ∑ j : Fin m, |X (i,j)| := by
      have ht (j : Fin m) : |Y (i,j)| ≤ |X (i,j)| + |X (i,j) - Y (i,j)| := by
        have hh := abs_sub (X (i,j)) (X (i,j) - Y (i,j))
        rwa [sub_sub_cancel] at hh
      have hh := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => ht j)
      rw [Finset.sum_add_distrib] at hh
      linarith [hdiff i]
    have h' := h.trans (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg m))
    rw [← mul_div_assoc] at h'
    have h'' := (div_le_div_iff₀ hmpos (Nat.cast_pos.mpr hm)).mp h'
    have hm2 : (m : ℝ) = Real.sqrt m * Real.sqrt m :=
      (Real.mul_self_sqrt (Nat.cast_nonneg m)).symm
    conv_lhs at h'' => rw [hm2]
    have hv : c * Real.sqrt m * ‖euclideanRow Y i‖ ≤ 2 * (∑ j : Fin m, |X (i,j)|) := by
      exact le_of_mul_le_mul_right (by convert h'' using 1; ring) hmpos
    dsimp [C]
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc hmpos), mul_comm]
    exact hv
  let y : Hilb ℝ n := ∑ j, euclideanAbsVec (euclideanColumn X j)
  have hcost : ‖Y‖ ≤ C * ‖y‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    rw [euclideanMatrix_norm_sq_rows, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_pow, ← row_abs_sum_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2
  refine hcost.trans (mul_le_mul_of_nonneg_left ?_ hC)
  simpa only [y, columnNormSum, euclideanAbsVec_norm] using norm_sum_le Finset.univ
    (fun j => euclideanAbsVec (euclideanColumn X j))

end ScalarPlusNuclear.Proofs
