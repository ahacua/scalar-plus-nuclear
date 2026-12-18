import ScalarPlusNuclear.Proofs.MatrixTrimmedResidual

noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {n m : ℕ}

/-- Lift the rowwise projection of the retained matrix back to the original
row and column subspaces, with bounds on its size and retained error. -/
theorem exists_masked_matrix_correction
    (hn : 0 < n) (hm : 0 < m) (s : Finset (Fin n)) (t : Finset (Fin m))
    (V : Submodule ℝ (Hilb ℝ n)) (W : Submodule ℝ (Hilb ℝ m))
    {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hV : EuclideanKashin κ V) (hW : EuclideanKashin c W)
    (hs : Real.sqrt (((sᶜ).card : ℝ) / n) ≤ κ / 2)
    (ht : Real.sqrt (((tᶜ).card : ℝ) / m) ≤ c / 2)
    (X Y : EuclideanMatrix n m) (hX : ∀ j, euclideanColumn X j ∈ V)
    (hY : ∀ i, euclideanRow Y i ∈ W) :
    ∃ A : EuclideanMatrix n m,
      (∀ j, euclideanColumn A j ∈ V) ∧ (∀ i, euclideanRow A i ∈ W) ∧
      ‖maskMatrix s t (X - A)‖ ≤ ‖maskMatrix s t (X - Y)‖ ∧
      ‖A‖ ≤ (2 / κ) * (2 / c) * (‖maskMatrix s t (X - Y)‖ + ‖Y‖) := by
  have hκ₀ : 0 ≤ 2 / κ := by positivity
  have hc₀ : 0 ≤ 2 / c := by positivity
  obtain ⟨L, hL, hLV, hLs⟩ := exists_maskedLift hn s V hκ hV hs
  obtain ⟨K, hK, hKW, hKt⟩ := exists_maskedLift hm t W hc hW ht
  let U := maskedSubmodule t W
  let M := maskMatrix s t X
  let B := matrixOnRows U.starProjection M
  let D := matrixOnColumns L B
  let A := matrixOnRows K D
  have hBrows (i : Fin n) : euclideanRow B i ∈ U := by
    change euclideanRow (matrixOnRows U.starProjection M) i ∈ U
    rw [euclideanRow_matrixOnRows]
    exact U.starProjection_apply_mem _
  have hBcols (j : Fin m) : euclideanColumn B j ∈ maskedSubmodule s V := by
    change euclideanColumn (matrixOnRows U.starProjection M) j ∈ _
    rw [euclideanColumn_matrixOnRows]
    exact Submodule.sum_mem _ (fun k _ =>
      Submodule.smul_mem _ _ (maskMatrix_columns_mem s t X V hX k))
  have hmaskD : matrixOnColumns (euclideanMask s) D = B := by
    ext ⟨i, j⟩
    change euclideanColumn (matrixOnColumns (euclideanMask s) (matrixOnColumns L B)) j i = _
    rw [euclideanColumn_matrixOnColumns, euclideanColumn_matrixOnColumns, hLs _ (hBcols j)]
    rfl
  have hmaskA : maskMatrix s t A = B := by
    change matrixOnRows (euclideanMask t) (matrixOnColumns (euclideanMask s) (matrixOnRows K D)) = _
    rw [matrixOnColumns_matrixOnRows, hmaskD]
    ext ⟨i, j⟩
    change euclideanRow (matrixOnRows (euclideanMask t) (matrixOnRows K B)) i j = _
    rw [euclideanRow_matrixOnRows, euclideanRow_matrixOnRows, hKt _ (hBrows i)]
    rfl
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro j
    change euclideanColumn (matrixOnRows K D) j ∈ V
    rw [euclideanColumn_matrixOnRows]
    exact Submodule.sum_mem _ (fun k _ =>
      Submodule.smul_mem _ _ (hLV (euclideanColumn B k)))
  · intro i
    change euclideanRow (matrixOnRows K D) i ∈ W
    rw [euclideanRow_matrixOnRows]
    exact hKW _
  · have hproj (i : Fin n) : Uᗮ.starProjection (euclideanRow (maskMatrix s t Y) i) = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
      exact maskMatrix_rows_mem s t Y W hY i
    have hproj' : matrixOnRows Uᗮ.starProjection (maskMatrix s t Y) = 0 := by
      ext ⟨i, j⟩
      change Uᗮ.starProjection (euclideanRow (maskMatrix s t Y) i) j = _
      rw [hproj]
      rfl
    have herror : M - B = matrixOnRows Uᗮ.starProjection (maskMatrix s t (X - Y)) := by
      rw [maskMatrix_sub, map_sub, hproj', sub_zero]
      ext ⟨i, j⟩
      change M (i, j) - U.starProjection (euclideanRow M i) j =
        Uᗮ.starProjection (euclideanRow M i) j
      have he : euclideanRow M i - U.starProjection (euclideanRow M i) =
          Uᗮ.starProjection (euclideanRow M i) := by
        rw [sub_eq_iff_eq_add, add_comm, U.starProjection_add_starProjection_orthogonal]
      exact congrArg (fun x : Hilb ℝ m => x j) he
    rw [maskMatrix_sub, hmaskA]
    change ‖M - B‖ ≤ _
    rw [herror]
    simpa only [one_mul] using (matrixOnRows Uᗮ.starProjection).le_of_opNorm_le
      ((matrixOnRows_norm_le _).trans (Submodule.starProjection_norm_le _)) (maskMatrix s t (X - Y))
  · have hB : ‖B‖ ≤ ‖M‖ := by
      simpa only [one_mul] using (matrixOnRows U.starProjection).le_of_opNorm_le
        ((matrixOnRows_norm_le _).trans (Submodule.starProjection_norm_le _)) M
    have hD : ‖D‖ ≤ (2 / κ) * ‖B‖ :=
      (matrixOnColumns L).le_of_opNorm_le ((matrixOnColumns_norm_le _).trans hL) B
    have hA : ‖A‖ ≤ (2 / c) * ‖D‖ :=
      (matrixOnRows K).le_of_opNorm_le ((matrixOnRows_norm_le _).trans hK) D
    have hM : ‖M‖ ≤ ‖maskMatrix s t (X - Y)‖ + ‖Y‖ := by
      have he : M = maskMatrix s t (X - Y) + maskMatrix s t Y := by
        rw [maskMatrix_sub, sub_add_cancel]
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (maskMatrix_norm_le s t Y))
    calc
      ‖A‖ ≤ (2 / c) * ‖D‖ := hA
      _ ≤ (2 / c) * ((2 / κ) * ‖B‖) := mul_le_mul_of_nonneg_left hD hc₀
      _ ≤ (2 / c) * ((2 / κ) * ‖M‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hκ₀) hc₀
      _ ≤ (2 / c) * ((2 / κ) * (‖maskMatrix s t (X - Y)‖ + ‖Y‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM hκ₀) hc₀
      _ = _ := by ring

end ScalarPlusNuclear.Proofs
