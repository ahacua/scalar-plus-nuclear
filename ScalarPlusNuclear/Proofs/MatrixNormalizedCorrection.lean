import ScalarPlusNuclear.Proofs.MatrixCorrection
import ScalarPlusNuclear.Proofs.MatrixMixedNorms

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {n m : ℕ}

private theorem card_compl_cast {d : ℕ} (s : Finset (Fin d)) :
    ((sᶜ).card : ℝ) = d - (s.card : ℝ) := by
  rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub]
  simpa using Finset.card_le_univ s

private theorem matrix_columns_sub (X A : EuclideanMatrix n m) (j : Fin m) :
    euclideanColumn (X - A) j = euclideanColumn X j - euclideanColumn A j := rfl

theorem exists_normalized_matrix_correction
    (hn : 0 < n) (hm : 0 < m)
    (V : Submodule ℝ (Hilb ℝ n)) (W : Submodule ℝ (Hilb ℝ m))
    {κ c β δ γ ζ η : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hV : EuclideanKashin κ V) (hW : EuclideanKashin c W)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hκβ : Real.sqrt β ≤ κ / 2) (hcβ : Real.sqrt β ≤ c / 2)
    (hδ : 0 < δ) (hγ : 0 < γ) (hζ : 0 < ζ)
    (hsparse : DeletionSparseLower V W β δ γ)
    (hη : η ≤ β * ((1 - β) * δ * ζ))
    (X Y : EuclideanMatrix n m) (hX : ∀ j, euclideanColumn X j ∈ V)
    (hY : ∀ i, euclideanRow Y i ∈ W)
    (hcolumn : columnNormSum X = (m : ℝ) * Real.sqrt n)
    (hrows : ∀ i : Fin n, (∑ j : Fin m, |X (i,j) - Y (i,j)|) ≤ ∑ j : Fin m, |X (i,j)|)
    (habs : matrixAbsSum (X - Y) ≤ (n : ℝ) * m * η) :
    ∃ A : EuclideanMatrix n m,
      (∀ j, euclideanColumn A j ∈ V) ∧ (∀ i, euclideanRow A i ∈ W) ∧
      columnNormSum (X - A) ≤
        (2 / κ * ((1 + γ⁻¹) * ζ) + η / κ +
          Real.sqrt β * (2 / (κ * c) + (2 / κ) * (2 / c) * ((1 + γ⁻¹) * ζ + 2 / c))) *
            ((m : ℝ) * Real.sqrt n) := by
  let S := Real.sqrt (n : ℝ)
  let T := Real.sqrt (m : ℝ)
  let q := (1 + γ⁻¹) * ζ
  let D := (2 / κ) * (2 / c)
  let P := (m : ℝ) * S
  have hS : 0 < S := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hT : 0 < T := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hS2 : S ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hT2 : T ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have C := exists_trimmed_residual hn hm V W X Y hX hY hβ₁ hδ hγ hζ hsparse
    (habs.trans (mul_le_mul_of_nonneg_left hη (by positivity)))
  obtain ⟨s, t, hs, ht, htrim⟩ := C
  have hs₀ : ((sᶜ).card : ℝ) ≤ β * n := by rw [card_compl_cast]; linarith
  have ht₀ : ((tᶜ).card : ℝ) ≤ β * m := by rw [card_compl_cast]; linarith
  have hsr : Real.sqrt (((sᶜ).card : ℝ) / n) ≤ κ / 2 := by
    apply le_trans (Real.sqrt_le_sqrt ?_) hκβ
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr hs₀
  have htr : Real.sqrt (((tᶜ).card : ℝ) / m) ≤ c / 2 := by
    apply le_trans (Real.sqrt_le_sqrt ?_) hcβ
    exact (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr ht₀
  obtain ⟨A, hAcols, hArows, hAtrim, hA⟩ := exists_masked_matrix_correction
    hn hm s t V W hκ hc hV hW hsr htr X Y hX hY
  refine ⟨A, hAcols, hArows, ?_⟩
  have htrim' : ‖maskMatrix s t (X - Y)‖ ≤ q * (S * T) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg n)] at htrim
    exact htrim.trans_eq (by dsimp [q, S, T]; ring)
  have hYnorm : ‖Y‖ ≤ (2 / c) * (S * T) := by
    refine (norm_le_columnNormSum_of_rows hm W hc hW X Y hY hrows).trans_eq ?_
    rw [hcolumn]
    change (2 / (c * T)) * ((m : ℝ) * S) = _
    rw [← hT2]
    field_simp
    <;> ring
  have hAnorm : ‖A‖ ≤ D * ((q + 2 / c) * (S * T)) := by
    exact (hA.trans (mul_le_mul_of_nonneg_left (add_le_add htrim' hYnorm) hD)).trans_eq
      (by ring)
  have hdelT : Real.sqrt ((tᶜ).card : ℝ) ≤ Real.sqrt β * T := by
    rw [← Real.sqrt_mul hβ₀]
    exact Real.sqrt_le_sqrt ht₀
  have htT : Real.sqrt (t.card : ℝ) ≤ T := by
    apply Real.sqrt_le_sqrt
    have ht' : t.card ≤ m := by simpa using Finset.card_le_univ t
    exact_mod_cast ht'
  have hsmallcol (j : Fin m) (hj : j ∈ t) : ‖euclideanColumn (X - A) j‖ ≤
      (2 / κ) * ‖euclideanColumn (maskMatrix s t (X - A)) j‖ := by
    have he : euclideanColumn (maskMatrix s t (X - A)) j =
      euclideanMask s (euclideanColumn (X - A) j) := by
      ext i
      simp [euclideanColumn, hj]
    have hmem : euclideanColumn (X - A) j ∈ V := by
      rw [matrix_columns_sub]
      exact V.sub_mem (hX j) (hAcols j)
    rw [he, ← inv_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < κ / 2), mul_comm]
    exact euclideanMask_lower hn s V hV hsr hmem
  have hkept : (∑ j ∈ t, ‖euclideanColumn (X - A) j‖) ≤ (2 / κ) * q * P := by
    calc
      _ ≤ (2 / κ) * ∑ j ∈ t, ‖euclideanColumn (maskMatrix s t (X - A)) j‖ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hsmallcol
      _ ≤ (2 / κ) * (Real.sqrt (t.card : ℝ) * ‖maskMatrix s t (X - A)‖) :=
        mul_le_mul_of_nonneg_left (sum_column_norm_restrict_le _ _) (by positivity)
      _ ≤ (2 / κ) * (T * (q * (S * T))) := by
        gcongr
        exact hAtrim.trans htrim'
      _ = _ := by
        dsimp [P]
        rw [← hT2]
        ring
  have hdeletedX : (∑ j ∈ tᶜ, ‖euclideanColumn X j‖) ≤
      (η / κ + Real.sqrt β * (2 / (κ * c))) * P := by
    calc
      _ ≤ (κ * S)⁻¹ * (matrixAbsSum (X - Y) + S * (Real.sqrt ((tᶜ).card : ℝ) * ‖Y‖)) :=
        sum_deleted_column_norm_le hn V hκ hV X Y hX t
      _ ≤ (κ * S)⁻¹ * ((n : ℝ) * m * η + S * ((Real.sqrt β * T) * ((2 / c) * (S * T)))) := by
        gcongr
      _ = _ := by
        dsimp [P]
        rw [← hS2, ← hT2]
        field_simp
        <;> ring
  have hdeletedA : (∑ j ∈ tᶜ, ‖euclideanColumn A j‖) ≤
      Real.sqrt β * (D * (q + 2 / c)) * P := by
    calc
      _ ≤ Real.sqrt ((tᶜ).card : ℝ) * ‖A‖ := sum_column_norm_restrict_le _ _
      _ ≤ (Real.sqrt β * T) * (D * ((q + 2 / c) * (S * T))) := by gcongr
      _ = _ := by
        dsimp [P]
        rw [← hT2]
        ring
  have hdeleted : (∑ j ∈ tᶜ, ‖euclideanColumn (X - A) j‖) ≤
      (∑ j ∈ tᶜ, ‖euclideanColumn X j‖) + ∑ j ∈ tᶜ, ‖euclideanColumn A j‖ := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [matrix_columns_sub]
    exact norm_sub_le _ _
  change columnNormSum (X - A) ≤ (2 / κ * q + η / κ +
    Real.sqrt β * (2 / (κ * c) + D * (q + 2 / c))) * P
  rw [columnNormSum, ← Finset.sum_add_sum_compl t]
  exact (add_le_add hkept (hdeleted.trans (add_le_add hdeletedX hdeletedA))).trans_eq (by ring)

end ScalarPlusNuclear.Proofs
