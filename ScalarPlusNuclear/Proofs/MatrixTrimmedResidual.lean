import ScalarPlusNuclear.Proofs.MatrixDeletion

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {n m : ℕ}

def matrixAbsSum (A : EuclideanMatrix n m) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m, |A (i, j)|

theorem matrixAbsSum_nonneg (A : EuclideanMatrix n m) : 0 ≤ matrixAbsSum A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Select the retained rows and columns by their absolute entry sums. -/
theorem exists_low_mean_row_column_sets (hn : 0 < n) (hm : 0 < m)
    (E : EuclideanMatrix n m) {β τ : ℝ} (hτ : 0 < τ)
    (habs : matrixAbsSum E ≤ (n : ℝ) * m * (β * τ)) :
    ∃ (s : Finset (Fin n)) (t : Finset (Fin m)),
      (1 - β) * (n : ℝ) ≤ (s.card : ℝ) ∧ (1 - β) * (m : ℝ) ≤ (t.card : ℝ) ∧
      (∀ i ∈ s, (∑ j, |E (i, j)|) ≤ (m : ℝ) * τ) ∧
      (∀ j ∈ t, (∑ i, |E (i, j)|) ≤ (n : ℝ) * τ) := by
  classical
  let f (i : Fin n) : ℝ := ∑ j : Fin m, |E (i, j)|
  let g (j : Fin m) : ℝ := ∑ i : Fin n, |E (i, j)|
  let s : Finset (Fin n) := Finset.univ.filter fun i => f i ≤ (m : ℝ) * τ
  let t : Finset (Fin m) := Finset.univ.filter fun j => g j ≤ (n : ℝ) * τ
  have hs : sᶜ = Finset.univ.filter fun i => (m : ℝ) * τ < f i := by
    ext i
    simp [s, not_le]
  have ht : tᶜ = Finset.univ.filter fun j => (n : ℝ) * τ < g j := by
    ext j
    simp [t, not_le]
  have hsc : ((sᶜ).card : ℝ) ≤ β * n := by
    apply (le_of_mul_le_mul_right _ (mul_pos (Nat.cast_pos.mpr hm) hτ))
    rw [hs]
    refine (count_large_entries_mul_le_sum f
      (fun i => Finset.sum_nonneg fun _ _ => abs_nonneg _) _ _).trans ?_
    exact habs.trans_eq (by ring)
  have htc : ((tᶜ).card : ℝ) ≤ β * m := by
    apply (le_of_mul_le_mul_right _ (mul_pos (Nat.cast_pos.mpr hn) hτ))
    rw [ht]
    refine (count_large_entries_mul_le_sum g
      (fun j => Finset.sum_nonneg fun _ _ => abs_nonneg _) _ _).trans ?_
    have he : (∑ j, g j) = matrixAbsSum E := Finset.sum_comm
    rw [he]
    exact habs.trans_eq (by ring)
  have hsc' : ((sᶜ).card : ℝ) + (s.card : ℝ) = n := by
    exact_mod_cast (by simpa [Finset.card_compl] using
      Nat.sub_add_cancel (Finset.card_le_univ s) : (sᶜ).card + s.card = n)
  have htc' : ((tᶜ).card : ℝ) + (t.card : ℝ) = m := by
    exact_mod_cast (by simpa [Finset.card_compl] using
      Nat.sub_add_cancel (Finset.card_le_univ t) : (tᶜ).card + t.card = m)
  exact ⟨s, t, by linarith [hsc], by linarith [htc],
    fun i hi => (Finset.mem_filter.mp hi).2, fun j hj => (Finset.mem_filter.mp hj).2⟩

/-- Sparse lower bounds after deletion control the part of the residual which
survives the row and column cutoffs. -/
theorem exists_trimmed_residual (hn : 0 < n) (hm : 0 < m)
    (V : Submodule ℝ (Hilb ℝ n)) (W : Submodule ℝ (Hilb ℝ m))
    (X Y : EuclideanMatrix n m) (hX : ∀ j, euclideanColumn X j ∈ V)
    (hY : ∀ i, euclideanRow Y i ∈ W)
    {β δ γ ζ : ℝ} (hβ : β < 1) (hδ : 0 < δ) (hγ : 0 < γ) (hζ : 0 < ζ)
    (hsparse : DeletionSparseLower V W β δ γ)
    (habs : matrixAbsSum (X - Y) ≤ (n : ℝ) * m * (β * ((1 - β) * δ * ζ))) :
    ∃ (s : Finset (Fin n)) (t : Finset (Fin m)),
      (1 - β) * (n : ℝ) ≤ (s.card : ℝ) ∧ (1 - β) * (m : ℝ) ≤ (t.card : ℝ) ∧
      ‖maskMatrix s t (X - Y)‖ ≤
        (1 + γ⁻¹) * (Real.sqrt ((n : ℝ) * m) * ζ) := by
  classical
  let E := X - Y
  let τ := (1 - β) * δ * ζ
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨s, t, hs, ht, hsrow, htcol⟩ := exists_low_mean_row_column_sets hn hm E hτ habs
  let B := maskMatrix s t E
  let L := largeMatrixPart B ζ
  have hsupport (i : Fin n) (j : Fin m) (hne : L (i, j) ≠ 0) : i ∈ s ∧ j ∈ t := by
    by_contra h
    have hz : B (i, j) = 0 := by simp [B, h]
    change (if ζ < |B (i, j)| then B (i, j) else 0) ≠ 0 at hne
    exact hne (by simp [hz])
  have hrow (i : Fin n) : ((t.filter fun j => L (i, j) ≠ 0).card : ℝ) ≤ δ * t.card := by
    by_cases hi : i ∈ s
    · have hle := count_large_entries_mul_le_sum (fun j : Fin m => |E (i, j)|)
        (fun _ => abs_nonneg _) ζ t
      have hcases : t.filter (fun j => L (i, j) ≠ 0) ⊆ t.filter (fun j => ζ < |E (i, j)|) := by
        intro j hj
        obtain ⟨hjt, hL⟩ := Finset.mem_filter.mp hj
        apply Finset.mem_filter.mpr
        refine ⟨hjt, ?_⟩
        by_contra he
        apply hL
        change (if ζ < |B (i, j)| then B (i, j) else 0) = 0
        simp [B, hi, hjt, he]
      have hc := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hcases)) hζ.le
      apply le_of_mul_le_mul_right _ hζ
      refine (hc.trans hle).trans ((hsrow i hi).trans ?_)
      calc
        _ = δ * ((1 - β) * ↑m) * ζ := by dsimp [τ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hδ.le) hζ.le
    · have he : t.filter (fun j => L (i, j) ≠ 0) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        exact hi (hsupport i j (Finset.mem_filter.mp hj).2).1
      simpa [he] using (mul_nonneg hδ.le (Nat.cast_nonneg t.card))
  have hcol (j : Fin m) : ((s.filter fun i => L (i, j) ≠ 0).card : ℝ) ≤ δ * s.card := by
    by_cases hj : j ∈ t
    · have hle := count_large_entries_mul_le_sum (fun i : Fin n => |E (i, j)|)
        (fun _ => abs_nonneg _) ζ s
      have hcases : s.filter (fun i => L (i, j) ≠ 0) ⊆ s.filter (fun i => ζ < |E (i, j)|) := by
        intro i hi
        obtain ⟨his, hL⟩ := Finset.mem_filter.mp hi
        apply Finset.mem_filter.mpr
        refine ⟨his, ?_⟩
        by_contra he
        apply hL
        change (if ζ < |B (i, j)| then B (i, j) else 0) = 0
        simp [B, his, hj, he]
      have hc := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hcases)) hζ.le
      apply le_of_mul_le_mul_right _ hζ
      refine (hc.trans hle).trans ((htcol j hj).trans ?_)
      calc
        _ = δ * ((1 - β) * ↑n) * ζ := by dsimp [τ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hδ.le) hζ.le
    · have he : s.filter (fun i => L (i, j) ≠ 0) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact hj (hsupport i j (Finset.mem_filter.mp hi).2).2
      simpa [he] using (mul_nonneg hδ.le (Nat.cast_nonneg s.card))
  refine ⟨s, t, hs, ht, ?_⟩
  have h := norm_le_of_sparse_matrix_kernel (doubleOrthogonalResidual s t V W)
    (doubleOrthogonalResidual_norm_le s t V W) B
    (doubleOrthogonalResidual_masked_sub_zero s t V W X Y hX hY)
    hγ hζ.le (hsparse s t hs ht L hsupport hrow hcol)
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using h

end ScalarPlusNuclear.Proofs
