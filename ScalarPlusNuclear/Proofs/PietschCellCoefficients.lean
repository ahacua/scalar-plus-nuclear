import ScalarPlusNuclear.Proofs.PietschTables
import ScalarPlusNuclear.Proofs.Pietsch

noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {E H ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

def cellVectors (J : DualBallTable E →L[ℝ] H) (cell : ι → Set (UnitDual E)) : ι → H :=
  fun i => J (tableIndicator (cell i))

def normalizedCellVectors (J : DualBallTable E →L[ℝ] H) (cell : ι → Set (UnitDual E)) : ι → H :=
  fun i => ‖cellVectors J cell i‖⁻¹ • cellVectors J cell i

def cellCoefficients (J : DualBallTable E →L[ℝ] H) (cell : ι → Set (UnitDual E)) :
    ι → Dual ℝ E :=
  fun i => (innerSL ℝ (normalizedCellVectors J cell i)).comp (J.comp evaluationTable)

omit [Fintype ι] in
theorem cellVectors_orthogonal (J : DualBallTable E →L[ℝ] H) (cell : ι → Set (UnitDual E))
    (hcell : Pairwise (fun i j => Disjoint (cell i) (cell j)))
    {q : PietschPairing (DualBallTable E)} (hq : q ∈ tableGrams E)
    (hJ : ∀ x y, ⟪J x, J y⟫_ℝ = q (x, y)) :
    Pairwise fun i j => ⟪cellVectors J cell i, cellVectors J cell j⟫_ℝ = 0 := by
  intro i j hij
  exact (hJ _ _).trans (tableGram_indicators_disjoint hq (hcell hij))

/-- The projection coefficients of a finite partition have unit square-summed dual cost. -/
theorem cellCoefficients_cost (J : DualBallTable E →L[ℝ] H) (cell : ι → Set (UnitDual E))
    (hcell : Pairwise (fun i j => Disjoint (cell i) (cell j)))
    (hsum : (∑ i, tableIndicator (cell i)) = 1)
    {q : PietschPairing (DualBallTable E)} (hq : q ∈ tableGrams E)
    (hJ : ∀ x y, ⟪J x, J y⟫_ℝ = q (x, y)) :
    (∑ i, ‖cellCoefficients J cell i‖ ^ 2) ≤ 1 := by
  classical
  let v := cellVectors J cell
  have hvNorm (i : ι) : ‖cellCoefficients J cell i‖ ≤ ‖v i‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    change ‖⟪‖v i‖⁻¹ • v i, J (evaluationTable x)⟫_ℝ‖ ≤ ‖v i‖ * ‖x‖
    by_cases hvi : v i = 0
    · simp [hvi]
    have hpos : 0 < ‖v i‖ := norm_pos_iff.mpr hvi
    have hbound := tableGram_indicator_bound hq (evaluationTable x) (cell i)
    have hself : q (tableIndicator (cell i), tableIndicator (cell i)) = ‖v i‖ ^ 2 :=
      (hJ _ _).symm.trans (real_inner_self_eq_norm_sq _)
    have hEval : ‖evaluationTable x‖ ≤ ‖x‖ :=
      lp.norm_le_of_forall_le (norm_nonneg _) fun f => by
        change ‖f.val x‖ ≤ ‖x‖
        simpa only [one_mul] using f.val.le_of_opNorm_le (mem_closedBall_zero_iff.mp f.prop) x
    rw [real_inner_smul_left, real_inner_comm (J (evaluationTable x)) (v i), Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    change ‖v i‖⁻¹ * |⟪J (evaluationTable x), J (tableIndicator (cell i))⟫_ℝ| ≤ _
    rw [hJ]
    calc
      _ ≤ ‖v i‖⁻¹ * (‖evaluationTable x‖ * ‖v i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hself ▸ hbound) (inv_nonneg.mpr (norm_nonneg _))
      _ = ‖v i‖ * ‖evaluationTable x‖ := by field_simp
      _ ≤ ‖v i‖ * ‖x‖ := mul_le_mul_of_nonneg_left hEval (norm_nonneg _)
  have hv := cellVectors_orthogonal J cell hcell hq hJ
  have hdiag (i : ι) : (∑ j, ⟪v i, v j⟫_ℝ) = ‖v i‖ ^ 2 := by
    rw [Finset.sum_eq_single i]
    · exact real_inner_self_eq_norm_sq _
    · intro j _ hij
      exact hv hij.symm
    · simp
  have hvsum : (∑ i, v i) = J 1 := by
    rw [← hsum, map_sum]
    rfl
  calc
    _ ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hvNorm i) 2
    _ = ⟪∑ i, v i, ∑ i, v i⟫_ℝ := by
      simp only [sum_inner, inner_sum]
      rw [Finset.sum_comm]
      simp only [hdiag]
    _ = 1 := by rw [hvsum, hJ, tableGram_one hq]

def cellSpan (J : DualBallTable E →L[ℝ] H) (cell : ι → Set (UnitDual E)) : Submodule ℝ H :=
  Submodule.span ℝ (Set.range (cellVectors J cell))

instance cellSpan_finite (J : DualBallTable E →L[ℝ] H) (cell : ι → Set (UnitDual E)) :
    FiniteDimensional ℝ (cellSpan J cell) := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem cellStarProjection_eq_sum [CompleteSpace H] (J : DualBallTable E →L[ℝ] H)
    (cell : ι → Set (UnitDual E)) (hcell : Pairwise (fun i j => Disjoint (cell i) (cell j)))
    {q : PietschPairing (DualBallTable E)} (hq : q ∈ tableGrams E)
    (hJ : ∀ x y, ⟪J x, J y⟫_ℝ = q (x, y)) (z : H) :
    (cellSpan J cell).starProjection z =
      ∑ i, ⟪normalizedCellVectors J cell i, z⟫_ℝ • normalizedCellVectors J cell i := by
  classical
  let v := cellVectors J cell
  let u := normalizedCellVectors J cell
  let W := cellSpan J cell
  let p : H := ∑ i, ⟪u i, z⟫_ℝ • u i
  have hv (i : ι) : v i ∈ W := Submodule.subset_span (Set.mem_range_self i)
  have hp : p ∈ W := W.sum_mem fun i _ => W.smul_mem _ (W.smul_mem _ (hv i))
  refine W.eq_starProjection_of_mem_of_inner_eq_zero hp ?_
  have hgen (i : ι) : ⟪z - p, v i⟫_ℝ = 0 := by
    have hoff := cellVectors_orthogonal J cell hcell hq hJ
    change ⟪z - ∑ j, ⟪u j, z⟫_ℝ • u j, v i⟫_ℝ = 0
    rw [inner_sub_left, sum_inner, Finset.sum_eq_single i]
    · by_cases hi : v i = 0
      · simp [hi]
      have hn : ‖v i‖ ≠ 0 := norm_ne_zero_iff.mpr hi
      change ⟪z, v i⟫_ℝ - ⟪⟪‖v i‖⁻¹ • v i, z⟫_ℝ • (‖v i‖⁻¹ • v i), v i⟫_ℝ = 0
      rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm z (v i)]
      field_simp
      ring
    · intro j _ hji
      change ⟪⟪u j, z⟫_ℝ • (‖v j‖⁻¹ • v j), v i⟫_ℝ = 0
      rw [real_inner_smul_left, real_inner_smul_left, hoff hji, mul_zero, mul_zero]
    · simp
  have hW : W ≤ LinearMap.ker (innerSL ℝ (z - p)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.mpr (hgen i)
  intro w hw
  exact LinearMap.mem_ker.mp (hW hw)

end ScalarPlusNuclear.Proofs
