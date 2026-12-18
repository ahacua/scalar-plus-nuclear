import ScalarPlusNuclear.Proofs.MatrixNormalizedCorrection
import ScalarPlusNuclear.Proofs.MatrixColumnRows

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {n m : ℕ}

theorem matrixAbsSum_smul (a : ℝ) (A : EuclideanMatrix n m) :
    matrixAbsSum (a • A) = |a| * matrixAbsSum A := by
  simp only [matrixAbsSum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

private theorem columnCost_le_of_normed_table
    (hn : 0 < n) (hm : 0 < m) (U : Submodule ℝ (Coordinates n)) (V : Submodule ℝ (Coordinates m))
    {κ c β δ γ ζ η : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hU : EuclideanKashin κ (euclideanSubmodule U)) (hV : EuclideanKashin c (euclideanSubmodule V)ᗮ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hκβ : Real.sqrt β ≤ κ / 2) (hcβ : Real.sqrt β ≤ c / 2)
    (hδ : 0 < δ) (hγ : 0 < γ) (hζ : 0 < ζ)
    (hsparse : DeletionSparseLower (euclideanSubmodule U) (euclideanSubmodule V)ᗮ β δ γ)
    (hη₀ : 0 < η) (hη : η ≤ β * ((1 - β) * δ * ζ))
    (hbudget : 2 / κ * ((1 + γ⁻¹) * ζ) + η / κ +
        Real.sqrt β * (2 / (κ * c) + (2 / κ) * (2 / c) * ((1 + γ⁻¹) * ζ + 2 / c)) ≤ 1 / 2)
    (z : operatorTables U V) :
    sInf {a : ℝ | ∃ u : Fin m → U, matrixColumnLift U V u = z ∧ a = columnNormSum (matrixFromColumns u)}
      ≤ (∑ i, ‖z.val i‖) / (η * Real.sqrt n) := by
  classical
  let S := Real.sqrt (n : ℝ)
  let P := (m : ℝ) * S
  let B := ∑ i, ‖z.val i‖
  let costs := {a : ℝ | ∃ u : Fin m → U, matrixColumnLift U V u = z ∧
    a = columnNormSum (matrixFromColumns u)}
  let a := sInf costs
  have hS : 0 < S := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hS2 : S ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hP : 0 < P := mul_pos (Nat.cast_pos.mpr hm) hS
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hne : costs.Nonempty := by
    obtain ⟨u, hu⟩ := (matrixColumnLift_surjective U V) z
    exact ⟨_, u, hu, rfl⟩
  have hbd : BddBelow costs := by
    refine ⟨0, ?_⟩
    rintro x ⟨u, _, hu⟩
    rw [hu]
    exact columnNormSum_nonneg (matrixFromColumns u)
  change a ≤ B / (η * S)
  by_contra! hh
  have ha : 0 < a := lt_of_le_of_lt (div_nonneg hB (mul_nonneg hη₀.le hS.le)) hh
  obtain ⟨b, ⟨u, hu, hb⟩, hlt⟩ := exists_lt_of_csInf_lt hne (show a < 2 * a by linarith)
  let X := matrixFromColumns u
  have hxlow : a ≤ columnNormSum X := by
    rw [← hb]
    exact csInf_le hbd ⟨u, hu, hb⟩
  have hxup : columnNormSum X < 2 * a := by rwa [← hb]
  have hxpos : 0 < columnNormSum X := ha.trans_le hxlow
  let r := P / columnNormSum X
  have hr : 0 < r := div_pos hP hxpos
  have hrX : r * columnNormSum X = P := div_mul_cancel₀ _ hxpos.ne'
  obtain ⟨Y, hY, hres⟩ := exists_norming_matrix_rows U V z u hu
  have hrcols (j : Fin m) : euclideanColumn (r • X) j ∈ euclideanSubmodule U := by
    change r • euclideanColumn X j ∈ euclideanSubmodule U
    exact (euclideanSubmodule U).smul_mem _ ((mem_euclideanSubmodule U _).mpr (u j).prop)
  have hrrows (i : Fin n) : euclideanRow (r • Y) i ∈ (euclideanSubmodule V)ᗮ := by
    change r • euclideanRow Y i ∈ (euclideanSubmodule V)ᗮ
    exact Submodule.smul_mem _ _ (hY i)
  have hrrows' (i : Fin n) :
      (∑ j : Fin m, |(r • X) (i,j) - (r • Y) (i,j)|) ≤ ∑ j : Fin m, |(r • X) (i,j)| := by
    change (∑ j : Fin m, |r * X (i,j) - r * Y (i,j)|) ≤ ∑ j : Fin m, |r * X (i,j)|
    simp only [← mul_sub, abs_mul, ← Finset.mul_sum, abs_of_pos hr]
    apply mul_le_mul_of_nonneg_left ((hres i).trans ?_) hr.le
    rw [← hu]
    exact matrixColumnLift_norm_row U V u i
  have hrabs : matrixAbsSum (r • X - r • Y) ≤ (n : ℝ) * m * η := by
    have hres' : matrixAbsSum (X - Y) ≤ B := Finset.sum_le_sum fun i _ => hres i
    have hb' : B ≤ η * S * columnNormSum X :=
      ((div_le_iff₀ (mul_pos hη₀ hS)).mp (hh.le.trans hxlow)).trans_eq (by ring)
    rw [← smul_sub, matrixAbsSum_smul, abs_of_pos hr]
    refine (mul_le_mul_of_nonneg_left (hres'.trans hb') hr.le).trans_eq ?_
    calc
      _ = η * S * (r * columnNormSum X) := by ring
      _ = _ := by rw [hrX]; dsimp [P]; rw [← hS2]; ring
  obtain ⟨A, hAcols, hArows, hAcost⟩ := exists_normalized_matrix_correction
    hn hm _ _ hκ hc hU hV hβ₀ hβ₁ hκβ hcβ hδ hγ hζ hsparse hη
    (r • X) (r • Y) hrcols hrrows (by rw [columnNormSum_smul, abs_of_pos hr, hrX]) hrrows' hrabs
  let X' := X - r⁻¹ • A
  have hX' (j : Fin m) : euclideanColumn X' j ∈ euclideanSubmodule U := by
    change euclideanColumn X j - r⁻¹ • euclideanColumn A j ∈ euclideanSubmodule U
    exact Submodule.sub_mem _ ((mem_euclideanSubmodule U _).mpr (u j).prop)
      (Submodule.smul_mem _ _ (hAcols j))
  let u' := matrixToColumns U X' hX'
  have huX' : matrixFromColumns u' = X' := matrixToColumns_matrixFromColumns U X' hX'
  have hu' : matrixColumnLift U V u' = z := by
    rw [← hu]
    apply matrixColumnLift_eq_of_row_difference
    rw [huX']
    have he : X' - matrixFromColumns u = -(r⁻¹ • A) := by
      change (X - r⁻¹ • A) - X = _
      abel
    rw [he]
    intro i
    change -(r⁻¹ • euclideanRow A i) ∈ (euclideanSubmodule V)ᗮ
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (hArows i))
  have hrescale : r • X' = r • X - A := by
    dsimp [X']
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hcost : columnNormSum X' ≤ (1 / 2 : ℝ) * columnNormSum X := by
    apply le_of_mul_le_mul_left _ hr
    rw [← abs_of_pos hr, ← columnNormSum_smul, hrescale]
    rw [abs_of_pos hr]
    calc
      _ ≤ (1 / 2 : ℝ) * P := hAcost.trans
        (mul_le_mul_of_nonneg_right hbudget hP.le)
      _ = _ := by rw [← hrX]; ring
  have hx' : columnNormSum X' ∈ costs := ⟨u', hu', congrArg columnNormSum huX'.symm⟩
  linarith [csInf_le hbd hx', hcost, hxup]

/-- The deterministic implication in the extension estimate. All constants
come from the two Kashin bounds and the deletion-uniform sparse estimate. -/
theorem acBlock_extension_of_deletionSparseLower
    (hn : 0 < n) (hm : 0 < m) (U : Submodule ℝ (Coordinates n)) (V : Submodule ℝ (Coordinates m))
    {κ c β δ γ ζ η : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hU : EuclideanKashin κ (euclideanSubmodule U)) (hV : EuclideanKashin c (euclideanSubmodule V)ᗮ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hκβ : Real.sqrt β ≤ κ / 2) (hcβ : Real.sqrt β ≤ c / 2)
    (hδ : 0 < δ) (hγ : 0 < γ) (hζ : 0 < ζ)
    (hsparse : DeletionSparseLower (euclideanSubmodule U) (euclideanSubmodule V)ᗮ β δ γ)
    (hη₀ : 0 < η) (hη : η ≤ β * ((1 - β) * δ * ζ))
    (hbudget : 2 / κ * ((1 + γ⁻¹) * ζ) + η / κ +
        Real.sqrt β * (2 / (κ * c) + (2 / κ) * (2 / c) * ((1 + γ⁻¹) * ζ + 2 / c)) ≤ 1 / 2) :
    ACBlock.extension U V η⁻¹ := by
  classical
  apply acBlock_extension_of_matrix_column_lifts U V (inv_nonneg.mpr hη₀.le)
  intro z ε hε
  let S := Real.sqrt (n : ℝ)
  have hS : 0 < S := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hS2 : S * S = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  let costs := {a : ℝ | ∃ u : Fin m → U, matrixColumnLift U V u = z ∧
    a = columnNormSum (matrixFromColumns u)}
  have hne : costs.Nonempty := by
    obtain ⟨u, hu⟩ := (matrixColumnLift_surjective U V) z
    exact ⟨_, u, hu, rfl⟩
  have ha : sInf costs ≤ (∑ i, ‖z.val i‖) / (η * S) :=
    columnCost_le_of_normed_table hn hm U V hκ hc hU hV hβ₀ hβ₁ hκβ hcβ hδ hγ hζ
      hsparse hη₀ hη hbudget z
  obtain ⟨b, ⟨u, hu, hb⟩, hcost⟩ := exists_lt_of_csInf_lt hne
    (ha.trans_lt (lt_add_of_pos_right _ (mul_pos hε hS)))
  refine ⟨u, hu, ?_⟩
  have hcoln : (∑ j, meanL1 (u j).val) ≤ columnNormSum (matrixFromColumns u) / S := by
    rw [columnNormSum, Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    have h := meanL1_le_sqrt_meanPair (u j).val
    change meanL1 (u j).val ≤ Real.sqrt (meanPair
      (euclideanColumn (matrixFromColumns u) j).ofLp (euclideanColumn (matrixFromColumns u) j).ofLp) at h
    rw [sqrt_meanPair_euclidean] at h
    exact h
  rw [← hb] at hcoln
  refine (hcoln.trans (div_le_div_of_nonneg_right hcost.le hS.le)).trans_eq ?_
  rw [add_div, mul_div_cancel_right₀ _ hS.ne', div_div, mul_assoc, hS2]
  ring

theorem exists_sparse_extension_budget {κ c β δ γ : ℝ}
    (hκ : 0 < κ) (hc : 0 < c) (hβ : 0 < β) (hβ₁ : β < 1) (hδ : 0 < δ) (hγ : 0 < γ)
    (hsmall : Real.sqrt β * (2 / (κ * c) + (2 / κ) * (2 / c) * (2 / c)) ≤ 1 / 8) :
    ∃ ζ η : ℝ, 0 < ζ ∧ 0 < η ∧ η ≤ β * ((1 - β) * δ * ζ) ∧
      2 / κ * ((1 + γ⁻¹) * ζ) + η / κ +
        Real.sqrt β * (2 / (κ * c) + (2 / κ) * (2 / c) * ((1 + γ⁻¹) * ζ + 2 / c)) ≤ 1 / 2 := by
  let C := (2 / κ + Real.sqrt β * ((2 / κ) * (2 / c))) * (1 + γ⁻¹)
  have hC : 0 < C := by dsimp [C]; positivity
  let ζ := (1 / 8) / C
  have hζ : 0 < ζ := div_pos (by norm_num) hC
  have hζC : C * ζ = 1 / 8 := by dsimp [ζ]; rw [mul_div_cancel₀ _ hC.ne']
  let η := min (β * ((1 - β) * δ * ζ)) (κ / 8)
  have hη : 0 < η := by dsimp [η]; positivity
  have hηκ : η / κ ≤ 1 / 8 := by
    apply (div_le_iff₀ hκ).mpr
    have h : η ≤ κ / 8 := min_le_right _ _
    exact h.trans_eq (by ring)
  refine ⟨ζ, η, hζ, hη, min_le_left _ _, ?_⟩
  calc
    _ = C * ζ + η / κ + Real.sqrt β * (2 / (κ * c) + (2 / κ) * (2 / c) * (2 / c)) := by
      dsimp [C]
      ring
    _ ≤ 1 / 8 + 1 / 8 + 1 / 8 := add_le_add (add_le_add hζC.le hηκ) hsmall
    _ ≤ _ := by norm_num

theorem uniform_acBlock_extension_of_deletionSparseLower {κ c β δ γ : ℝ}
    (hκ : 0 < κ) (hc : 0 < c) (hβ : 0 < β) (hβ₁ : β < 1)
    (hκβ : Real.sqrt β ≤ κ / 2) (hcβ : Real.sqrt β ≤ c / 2)
    (hδ : 0 < δ) (hγ : 0 < γ)
    (hsmall : Real.sqrt β * (2 / (κ * c) + (2 / κ) * (2 / c) * (2 / c)) ≤ 1 / 8) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (n m : ℕ), 0 < n → 0 < m →
      ∀ (U : Submodule ℝ (Coordinates n)) (V : Submodule ℝ (Coordinates m)),
        EuclideanKashin κ (euclideanSubmodule U) →
        EuclideanKashin c (euclideanSubmodule V)ᗮ →
        DeletionSparseLower (euclideanSubmodule U) (euclideanSubmodule V)ᗮ β δ γ →
        ACBlock.extension U V M := by
  obtain ⟨ζ, η, hζ, hη₀, hη, hb⟩ := exists_sparse_extension_budget hκ hc hβ hβ₁ hδ hγ hsmall
  refine ⟨max 1 η⁻¹, le_max_left _ _, ?_⟩
  intro n m hn hm U V hU hV hgood T d hd hT
  obtain ⟨L, hL, hLnorm⟩ := acBlock_extension_of_deletionSparseLower hn hm U V hκ hc hU hV
    hβ.le hβ₁ hκβ hcβ hδ hγ hζ hgood hη₀ hη hb T d hd hT
  exact ⟨L, hL, fun z => (hLnorm z).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hd) (meanL1_nonneg z))⟩

theorem deletionSparseLower_of_smaller_fraction {U : Submodule ℝ (Hilb ℝ n)}
    {V : Submodule ℝ (Hilb ℝ m)} {β₀ β δ γ : ℝ} (hβ : β ≤ β₀)
    (h : DeletionSparseLower U V β₀ δ γ) : DeletionSparseLower U V β δ γ := by
  intro s t hs ht A hA hrow hcol
  have hsc : (1 - β₀) * (n : ℝ) ≤ (1 - β) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left hβ 1) (Nat.cast_nonneg n)
  have htc : (1 - β₀) * (m : ℝ) ≤ (1 - β) * (m : ℝ) :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left hβ 1) (Nat.cast_nonneg m)
  exact h s t (hsc.trans hs) (htc.trans ht) A hA hrow hcol

/-- The retained-coordinate budget can always be reduced to meet the
deterministic correction bounds. -/
theorem exists_small_matrix_deletion_fraction {κ c β₀ : ℝ}
    (hκ : 0 < κ) (hc : 0 < c) (hβ₀ : 0 < β₀) :
    ∃ β : ℝ, 0 < β ∧ β ≤ β₀ ∧ β < 1 ∧ Real.sqrt β ≤ κ / 2 ∧ Real.sqrt β ≤ c / 2 ∧
      Real.sqrt β * (2 / (κ * c) + (2 / κ) * (2 / c) * (2 / c)) ≤ 1 / 8 := by
  let C := 2 / (κ * c) + (2 / κ) * (2 / c) * (2 / c)
  have hC : 0 < C := by dsimp [C]; positivity
  let s := min (Real.sqrt β₀) (min (1 / 2) (min (κ / 2) (min (c / 2) ((1 / 8) / C))))
  have hs : 0 < s := by
    dsimp [s]
    exact lt_min (Real.sqrt_pos.mpr hβ₀) (lt_min (by norm_num)
      (lt_min (by positivity) (lt_min (by positivity) (div_pos (by norm_num) hC))))
  have h₁ : s ≤ Real.sqrt β₀ := min_le_left _ _
  have h₂ : s ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : s ≤ κ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₄ : s ≤ c / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have h₅ : s ≤ (1 / 8) / C := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨s ^ 2, sq_pos_of_pos hs, ?_, ?_, ?_, ?_, ?_⟩
  · exact (pow_le_pow_left₀ hs.le h₁ 2).trans_eq (Real.sq_sqrt hβ₀.le)
  · exact (pow_le_pow_left₀ hs.le h₂ 2).trans_lt (by norm_num)
  · simpa only [Real.sqrt_sq hs.le] using h₃
  · simpa only [Real.sqrt_sq hs.le] using h₄
  · rw [Real.sqrt_sq hs.le]
    exact (le_div_iff₀ hC).mp h₅

end ScalarPlusNuclear.Proofs
