import ScalarPlusNuclear.Current
import ScalarPlusNuclear.Proofs.DisjointProjections
import ScalarPlusNuclear.Proofs.PowerCardinality
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section

open scoped Classical
open Cardinal

namespace ScalarPlusNuclear.Proofs

private def idealRankBudget : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 2) * idealRankBudget n

private def idealBlockRank (n : ℕ) : ℕ := (n + 1) * idealRankBudget n

private theorem idealRankBudget_pos (n : ℕ) : 0 < idealRankBudget n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

private theorem idealBlockRank_pos (n : ℕ) : 0 < idealBlockRank n :=
  Nat.mul_pos (by omega) (idealRankBudget_pos n)

private theorem idealRankBudget_sum (n : ℕ) :
    1 + ∑ i ∈ Finset.range n, idealBlockRank i = idealRankBudget n := by
  induction n with
  | zero => simp [idealRankBudget]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    simp only [idealRankBudget, idealBlockRank]
    ring

private def idealBlockNormBound (n : ℕ) : ℝ := 1 + 12 * Real.sqrt (idealBlockRank n : ℝ)

private theorem one_le_idealBlockNormBound (n : ℕ) : 1 ≤ idealBlockNormBound n := by
  unfold idealBlockNormBound
  exact le_add_of_nonneg_right (by positivity)

private def idealWeightBudget : ℕ → ℝ
  | 0 => 1
  | n + 1 => idealWeightBudget n / idealBlockNormBound n / (2 * ((n : ℝ) + 1))

private def idealBlockWeight (n : ℕ) : ℝ :=
  idealWeightBudget n / idealBlockNormBound n

private theorem idealWeightBudget_pos (n : ℕ) : 0 < idealWeightBudget n := by
  induction n with
  | zero => norm_num [idealWeightBudget]
  | succ n ih =>
    exact div_pos (div_pos ih (zero_lt_one.trans_le (one_le_idealBlockNormBound n))) (by positivity)

private theorem idealBlockWeight_pos (n : ℕ) : 0 < idealBlockWeight n :=
  div_pos (idealWeightBudget_pos n) (zero_lt_one.trans_le (one_le_idealBlockNormBound n))

private theorem idealWeightBudget_step (n : ℕ) : idealWeightBudget (n + 1) ≤ idealWeightBudget n / 2 := by
  have h := idealWeightBudget_pos n
  have hnorm := one_le_idealBlockNormBound n
  change idealBlockWeight n / (2 * ((n : ℝ) + 1)) ≤ idealWeightBudget n / 2
  apply (div_le_iff₀ (by positivity)).2
  calc
    idealBlockWeight n ≤ idealWeightBudget n := div_le_self h.le hnorm
    _ ≤ idealWeightBudget n / 2 * (2 * ((n : ℝ) + 1)) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem idealWeightBudget_shift (n k : ℕ) :
    idealWeightBudget (k + n) ≤ idealWeightBudget n * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + n = k + n + 1 by omega, pow_succ, ← mul_assoc]
    exact (idealWeightBudget_step (k + n)).trans
      (by simpa [div_eq_mul_inv] using div_le_div_of_nonneg_right ih (show (0 : ℝ) ≤ 2 by norm_num))

private theorem idealWeightBudget_summable : Summable idealWeightBudget := by
  refine Summable.of_nonneg_of_le (fun n => (idealWeightBudget_pos n).le) (fun n => ?_)
    (summable_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1))
  simpa [idealWeightBudget] using idealWeightBudget_shift 0 n

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private abbrev idealOperatorRank (T : Operators 𝕜 X) : Cardinal := T.toLinearMap.rank

private theorem idealOperatorRank_eq {T : Operators 𝕜 X} (hT : IsFiniteRank T) :
    idealOperatorRank T = (Module.finrank 𝕜 T.toLinearMap.range : Cardinal) := by
  have : FiniteDimensional 𝕜 T.toLinearMap.range := hT
  exact (Module.finrank_eq_rank 𝕜 _).symm

private theorem idealOperatorRank_sandwich_le (A T B : Operators 𝕜 X) :
    idealOperatorRank (A * T * B) ≤ idealOperatorRank T :=
  (LinearMap.rank_comp_le_left B.toLinearMap (A * T).toLinearMap).trans
    (LinearMap.rank_comp_le_right T.toLinearMap A.toLinearMap)

private theorem idealOperatorRank_smul_le (a : 𝕜) (T : Operators 𝕜 X) :
    idealOperatorRank (a • T) ≤ idealOperatorRank T := by
  simpa only [smul_mul_assoc, one_mul, mul_one] using
    idealOperatorRank_sandwich_le (a • (1 : Operators 𝕜 X)) T 1

private theorem idealOperatorRank_finsetSum_le {ι : Type} (s : Finset ι)
    (f : ι → Operators 𝕜 X) :
    idealOperatorRank (∑ i ∈ s, f i) ≤ ∑ i ∈ s, idealOperatorRank (f i) := by
  change (ContinuousLinearMap.coeLM 𝕜 (∑ i ∈ s, f i)).rank ≤ _
  rw [map_sum]
  apply LinearMap.rank_finsetSum_le

private theorem isFiniteRank_finsetSum {ι : Type} (s : Finset ι)
    (f : ι → Operators 𝕜 X) (hf : ∀ i ∈ s, IsFiniteRank (f i)) :
    IsFiniteRank (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    change FiniteDimensional 𝕜 (LinearMap.range (0 : X →ₗ[𝕜] X))
    rw [LinearMap.range_zero]
    infer_instance
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isFiniteRank_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private def idealBlockTerm (P : ℕ → Operators 𝕜 X) (M : Set ℕ) (n : ℕ) :
    Operators 𝕜 X :=
  (if n ∈ M then (idealBlockWeight n : 𝕜) else 0) • P n

private def idealBlockSum (P : ℕ → Operators 𝕜 X) (M : Set ℕ) : Operators 𝕜 X :=
  ∑' n, idealBlockTerm P M n

private def idealBlockPrefix (P : ℕ → Operators 𝕜 X) (M : Set ℕ) (n : ℕ) :
    Operators 𝕜 X :=
  ∑ j ∈ Finset.range n, idealBlockTerm P M j

private theorem idealBlockTerm_norm_le (P : ℕ → Operators 𝕜 X)
    (hP : ∀ n, ‖P n‖ ≤ 12 * Real.sqrt (idealBlockRank n : ℝ)) (M : Set ℕ) (n : ℕ) :
    ‖idealBlockTerm P M n‖ ≤ idealWeightBudget n := by
  by_cases h : n ∈ M
  · simp only [idealBlockTerm, ite_eq_left h, norm_smul, RCLike.norm_ofReal,
      abs_of_pos (idealBlockWeight_pos n)]
    calc
      _ ≤ idealBlockWeight n * idealBlockNormBound n :=
        mul_le_mul_of_nonneg_left ((hP n).trans (by unfold idealBlockNormBound; linarith))
          (idealBlockWeight_pos n).le
      _ = _ := div_mul_cancel₀ _ (zero_lt_one.trans_le (one_le_idealBlockNormBound n)).ne'
  · simp [idealBlockTerm, h, (idealWeightBudget_pos n).le]

private theorem idealBlockTerm_summable [CompleteSpace X] (P : ℕ → Operators 𝕜 X)
    (hP : ∀ n, ‖P n‖ ≤ 12 * Real.sqrt (idealBlockRank n : ℝ)) (M : Set ℕ) :
    Summable (idealBlockTerm P M) :=
  (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (idealBlockTerm_norm_le P hP M)
    idealWeightBudget_summable).of_norm

private theorem idealBlockSum_isApproximable [CompleteSpace X] (P : ℕ → Operators 𝕜 X)
    (hfin : ∀ n, IsFiniteRank (P n))
    (hP : ∀ n, ‖P n‖ ≤ 12 * Real.sqrt (idealBlockRank n : ℝ)) (M : Set ℕ) :
    IsApproximable (idealBlockSum P M) := by
  apply isClosed_closure.mem_of_tendsto (idealBlockTerm_summable P hP M).hasSum
  apply Filter.Eventually.of_forall
  intro s
  apply subset_closure
  exact isFiniteRank_finsetSum s _ fun n _ => isFiniteRank_smul (hfin n) _

private theorem idealBlockPrefix_rank_le (P : ℕ → Operators 𝕜 X)
    (hfin : ∀ n, IsFiniteRank (P n))
    (hrank : ∀ n, Module.finrank 𝕜 (P n).toLinearMap.range = idealBlockRank n)
    (M : Set ℕ) (n : ℕ) :
    idealOperatorRank (idealBlockPrefix P M n) ≤ (idealRankBudget n : Cardinal) := by
  apply (idealOperatorRank_finsetSum_le (Finset.range n) _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range n, (idealBlockRank j : Cardinal) := by
      apply Finset.sum_le_sum
      intro j _
      apply (idealOperatorRank_smul_le _ (P j)).trans
      rw [idealOperatorRank_eq (hfin j), hrank]
    _ ≤ (idealRankBudget n : Cardinal) := by
      rw [← Nat.cast_sum, ← idealRankBudget_sum]
      exact_mod_cast (Nat.le_add_left (∑ j ∈ Finset.range n, idealBlockRank j) 1)

private theorem idealBlockSum_sub_prefix_norm_le [CompleteSpace X] (P : ℕ → Operators 𝕜 X)
    (hP : ∀ n, ‖P n‖ ≤ 12 * Real.sqrt (idealBlockRank n : ℝ)) {M : Set ℕ} {n : ℕ}
    (hn : n ∉ M) :
    ‖idealBlockSum P M - idealBlockPrefix P M n‖ ≤ idealBlockWeight n / ((n : ℝ) + 1) := by
  have hs := idealBlockTerm_summable P hP M
  have ht : idealBlockTerm P M n = 0 := by simp [idealBlockTerm, hn]
  have heq : idealBlockSum P M - idealBlockPrefix P M n =
      ∑' k : ℕ, idealBlockTerm P M (k + (n + 1)) := by
    rw [sub_eq_iff_eq_add, add_comm]
    simpa only [idealBlockPrefix, Finset.sum_range_succ, ht, add_zero, idealBlockSum] using
      (hs.sum_add_tsum_nat_add (n + 1)).symm
  rw [heq]
  have hmaj : Summable (fun k : ℕ => idealWeightBudget (n + 1) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_left _
  have hb (k : ℕ) : ‖idealBlockTerm P M (k + (n + 1))‖ ≤
      idealWeightBudget (n + 1) * (1 / 2 : ℝ) ^ k :=
    (idealBlockTerm_norm_le P hP M _).trans (idealWeightBudget_shift _ _)
  calc
    _ ≤ ∑' k : ℕ, idealWeightBudget (n + 1) * (1 / 2 : ℝ) ^ k := by
      have hs' := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hmaj
      exact (norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_tsum hb hmaj)
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
      change idealBlockWeight n / (2 * ((n : ℝ) + 1)) * 2 = _
      have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp

private theorem idealBlockSum_on_range [CompleteSpace X] (P : ℕ → Operators 𝕜 X)
    (hP : ∀ n, ‖P n‖ ≤ 12 * Real.sqrt (idealBlockRank n : ℝ))
    (hidem : ∀ n, P n * P n = P n) (horth : ∀ i j, i ≠ j → P i * P j = 0)
    {M : Set ℕ} {n : ℕ} (hn : n ∈ M)
    {x : X} (hx : x ∈ LinearMap.range (P n).toLinearMap) :
    idealBlockSum P M x = (idealBlockWeight n : 𝕜) • x := by
  obtain ⟨y, rfl⟩ := hx
  let ev := ContinuousLinearMap.apply 𝕜 X (P n y)
  have he := ev.hasSum (idealBlockTerm_summable P hP M).hasSum
  have hzero (j : ℕ) (hj : j ≠ n) : idealBlockTerm P M j (P n y) = 0 := by
    change (if j ∈ M then (idealBlockWeight j : 𝕜) else 0) • ((P j * P n) y) = 0
    rw [horth j n hj, zero_apply, smul_zero]
  have hw := hasSum_single n (f := fun j => idealBlockTerm P M j (P n y)) hzero
  have heq := he.unique hw
  change idealBlockSum P M (P n y) = idealBlockTerm P M n (P n y) at heq
  change idealBlockSum P M (P n y) = (idealBlockWeight n : 𝕜) • P n y
  rw [heq]
  change (if n ∈ M then (idealBlockWeight n : 𝕜) else 0) • ((P n * P n) y) = _
  rw [ite_eq_left hn, hidem n]

private def finiteRankIdealSubspace : Submodule 𝕜 (Operators 𝕜 X) where
  carrier := {T | IsFiniteRank T}
  zero_mem' := by
    change FiniteDimensional 𝕜 (LinearMap.range (0 : X →ₗ[𝕜] X))
    rw [LinearMap.range_zero]
    infer_instance
  add_mem' := isFiniteRank_add
  smul_mem' a _ h := isFiniteRank_smul h a

private theorem ideal_isFiniteRank_mul_left (A : Operators 𝕜 X) {T : Operators 𝕜 X}
    (hT : IsFiniteRank T) : IsFiniteRank (A * T) := by
  let : FiniteDimensional 𝕜 T.toLinearMap.range := hT
  change FiniteDimensional 𝕜 (A.toLinearMap.comp T.toLinearMap).range
  rw [LinearMap.range_comp]
  infer_instance

private theorem ideal_isFiniteRank_mul_right (B : Operators 𝕜 X) {T : Operators 𝕜 X}
    (hT : IsFiniteRank T) : IsFiniteRank (T * B) := by
  let : FiniteDimensional 𝕜 T.toLinearMap.range := hT
  exact isFiniteRank_of_range_le T.toLinearMap.range (by
    change (T.toLinearMap.comp B.toLinearMap).range ≤ T.toLinearMap.range
    rw [LinearMap.range_comp]
    exact LinearMap.map_le_range)

private theorem ideal_isApproximable_mul_left (A : Operators 𝕜 X) {T : Operators 𝕜 X}
    (hT : IsApproximable T) : IsApproximable (A * T) :=
  map_mem_closure (f := fun B => A * B) (x := T) (continuous_const.mul continuous_id) hT
    (fun _ h => ideal_isFiniteRank_mul_left A h)

private theorem ideal_isApproximable_mul_right (B : Operators 𝕜 X) {T : Operators 𝕜 X}
    (hT : IsApproximable T) : IsApproximable (T * B) :=
  map_mem_closure (f := fun A => A * B) (x := T) (continuous_id.mul continuous_const) hT
    (fun _ h => ideal_isFiniteRank_mul_right B h)

private def idealBlockGenerators (P : ℕ → Operators 𝕜 X) (F : Set Branch) :
    Set (Operators 𝕜 X) :=
  {T | IsFiniteRank T ∨
    ∃ α ∈ F, ∃ A B : Operators 𝕜 X, T = A * idealBlockSum P (prefixIndices α) * B}

private def idealBlockGenerated (P : ℕ → Operators 𝕜 X) (F : Set Branch) :
    Submodule 𝕜 (Operators 𝕜 X) :=
  Submodule.span 𝕜 (idealBlockGenerators P F)

private theorem idealBlockGenerated_isTwoSided (P : ℕ → Operators 𝕜 X) (F : Set Branch) :
    Current.IsTwoSidedIdeal (idealBlockGenerated P F) := by
  intro A T hT
  induction hT using Submodule.span_induction with
  | mem B hB =>
    constructor <;> apply Submodule.subset_span
    · rcases hB with hB | ⟨α, hα, U, V, rfl⟩
      · exact Or.inl (ideal_isFiniteRank_mul_left A hB)
      · exact Or.inr ⟨α, hα, A * U, V, by simp only [mul_assoc]⟩
    · rcases hB with hB | ⟨α, hα, U, V, rfl⟩
      · exact Or.inl (ideal_isFiniteRank_mul_right A hB)
      · exact Or.inr ⟨α, hα, U, V * A, by simp only [mul_assoc]⟩
  | zero => simp
  | add B C _ _ hB hC =>
    rw [mul_add, add_mul]
    exact ⟨(idealBlockGenerated P F).add_mem hB.1 hC.1, (idealBlockGenerated P F).add_mem hB.2 hC.2⟩
  | smul a B _ hB =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact ⟨(idealBlockGenerated P F).smul_mem a hB.1, (idealBlockGenerated P F).smul_mem a hB.2⟩

private theorem idealBlockGenerated_le_approximable [CompleteSpace X] (P : ℕ → Operators 𝕜 X)
    (hfin : ∀ n, IsFiniteRank (P n))
    (hP : ∀ n, ‖P n‖ ≤ 12 * Real.sqrt (idealBlockRank n : ℝ)) (F : Set Branch)
    {T : Operators 𝕜 X} (hT : T ∈ idealBlockGenerated P F) : IsApproximable T := by
  let A := (finiteRankIdealSubspace (𝕜 := 𝕜) (X := X)).topologicalClosure
  have hle : idealBlockGenerated P F ≤ A := by
    apply Submodule.span_le.mpr
    intro B hB
    rcases hB with hB | ⟨α, hα, U, V, rfl⟩
    · exact subset_closure hB
    · exact ideal_isApproximable_mul_right V (ideal_isApproximable_mul_left U
        (idealBlockSum_isApproximable P hfin hP _))
  exact hle hT

private theorem idealExclusive_index (s : Finset Branch) (α : Branch) (hα : α ∉ s) (N : ℕ) :
    ∃ j : ℕ, N ≤ j ∧ j ∈ prefixIndices α ∧ ∀ β ∈ s, j ∉ prefixIndices β := by
  classical
  let bad := ⋃ β ∈ (s : Set Branch), prefixIndices α ∩ prefixIndices β
  have hbad : bad.Finite := s.finite_toSet.biUnion fun β hβ =>
    prefixIndices_inter_finite (fun h => hα (h ▸ hβ))
  obtain ⟨j, hj, hgt⟩ := ((prefixIndices_infinite α).sdiff hbad).exists_gt N
  exact ⟨j, hgt.le, hj.1, fun β hβ hjβ => hj.2 (Set.mem_iUnion₂.mpr ⟨β, hβ, hj.1, hjβ⟩)⟩

private theorem idealRankBound_of_mem_generated [CompleteSpace X] (P : ℕ → Operators 𝕜 X)
    (hfin : ∀ n, IsFiniteRank (P n))
    (hrank : ∀ n, Module.finrank 𝕜 (P n).toLinearMap.range = idealBlockRank n)
    (hP : ∀ n, ‖P n‖ ≤ 12 * Real.sqrt (idealBlockRank n : ℝ)) (F : Set Branch)
    {T : Operators 𝕜 X} (hT : T ∈ idealBlockGenerated P F) :
    ∃ s : Finset Branch, (↑s : Set Branch) ⊆ F ∧ ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, (∀ α ∈ s, n ∉ prefixIndices α) → ∃ R : Operators 𝕜 X,
        idealOperatorRank R ≤ ((m * idealRankBudget n : ℕ) : Cardinal) ∧
        ‖T - R‖ ≤ C * (idealBlockWeight n / ((n : ℝ) + 1)) := by
  classical
  induction hT using Submodule.span_induction with
  | mem B hB =>
    rcases hB with hB | ⟨α, hα, U, V, rfl⟩
    · refine ⟨∅, by simp, Module.finrank 𝕜 B.toLinearMap.range, 0, le_rfl, fun n _ => ⟨B, ?_, ?_⟩⟩
      · rw [idealOperatorRank_eq hB]
        exact_mod_cast Nat.le_mul_of_pos_right _ (idealRankBudget_pos n)
      · simp
    · refine ⟨{α}, by simp [hα], 1, ‖U‖ * ‖V‖, by positivity, fun n hn =>
        ⟨U * idealBlockPrefix P (prefixIndices α) n * V, ?_, ?_⟩⟩
      · rw [one_mul]
        exact (idealOperatorRank_sandwich_le _ _ _).trans (idealBlockPrefix_rank_le P hfin hrank _ _)
      · rw [← sub_mul, ← mul_sub]
        calc
          _ ≤ ‖U‖ * ‖idealBlockSum P (prefixIndices α) - idealBlockPrefix P (prefixIndices α) n‖ * ‖V‖ :=
            (norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ ‖U‖ * (idealBlockWeight n / ((n : ℝ) + 1)) * ‖V‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (idealBlockSum_sub_prefix_norm_le P hP (hn α (Finset.mem_singleton_self _)))
              (norm_nonneg _)) (norm_nonneg _)
          _ = _ := by ring
  | zero =>
    refine ⟨∅, by simp, 0, 0, le_rfl, fun _ _ => ⟨0, ?_, by simp⟩⟩
    change (0 : X →ₗ[𝕜] X).rank ≤ _
    simp
  | add B C _ _ hB hC =>
    obtain ⟨s, hs, m, c, hc, hB⟩ := hB
    obtain ⟨t, ht, k, d, hd, hC⟩ := hC
    refine ⟨s ∪ t, ?_, m + k, c + d, add_nonneg hc hd, fun n hn => ?_⟩
    · intro α hα
      rcases Finset.mem_union.mp hα with hα | hα
      · exact hs hα
      · exact ht hα
    · obtain ⟨R, hR, hBR⟩ := hB n fun α hα => hn α (Finset.mem_union_left _ hα)
      obtain ⟨S, hS, hCS⟩ := hC n fun α hα => hn α (Finset.mem_union_right _ hα)
      refine ⟨R + S, ?_, ?_⟩
      · change (R.toLinearMap + S.toLinearMap).rank ≤ _
        exact (LinearMap.rank_add_le _ _).trans (by
          rw [Nat.add_mul, Nat.cast_add]
          exact add_le_add hR hS)
      · rw [show B + C - (R + S) = (B - R) + (C - S) by abel, add_mul]
        exact (norm_add_le _ _).trans (add_le_add hBR hCS)
  | smul a B _ hB =>
    obtain ⟨s, hs, m, c, hc, hB⟩ := hB
    refine ⟨s, hs, m, ‖a‖ * c, by positivity, fun n hn => ?_⟩
    obtain ⟨R, hR, hBR⟩ := hB n hn
    refine ⟨a • R, (idealOperatorRank_smul_le a R).trans hR, ?_⟩
    rw [← smul_sub, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hBR (norm_nonneg _)

private theorem idealBlockSum_not_mem_generated [CompleteSpace X] (P : ℕ → Operators 𝕜 X)
    (hfin : ∀ n, IsFiniteRank (P n))
    (hrank : ∀ n, Module.finrank 𝕜 (P n).toLinearMap.range = idealBlockRank n)
    (hP : ∀ n, ‖P n‖ ≤ 12 * Real.sqrt (idealBlockRank n : ℝ))
    (hidem : ∀ n, P n * P n = P n) (horth : ∀ i j, i ≠ j → P i * P j = 0)
    {F : Set Branch} {α : Branch} (hα : α ∉ F) :
    idealBlockSum P (prefixIndices α) ∉ idealBlockGenerated P F := by
  intro h
  obtain ⟨s, hs, m, C, hC, hbound⟩ := idealRankBound_of_mem_generated P hfin hrank hP F h
  obtain ⟨N, hN⟩ := exists_nat_gt C
  obtain ⟨j, hj, hjα, hjβ⟩ := idealExclusive_index s α (fun ha => hα (hs ha)) (max m N)
  obtain ⟨R, hR, hdist⟩ := hbound j hjβ
  let U := (P j).toLinearMap.range
  let L : U →ₗ[𝕜] X := R.toLinearMap.comp U.subtype
  have hsmall : idealOperatorRank R < ((idealBlockRank j : ℕ) : Cardinal) := by
    apply hR.trans_lt
    exact_mod_cast Nat.mul_lt_mul_of_pos_right
      (show m < j + 1 by omega) (idealRankBudget_pos j)
  have hnot : ¬ Function.Injective L := by
    intro hinj
    have hLU : L.rank = Module.rank 𝕜 U := rank_range_of_injective L hinj
    have hLU' : L.rank ≤ idealOperatorRank R := LinearMap.rank_comp_le_left _ _
    have hUrank : Module.rank 𝕜 U = (idealBlockRank j : Cardinal) := by
      change idealOperatorRank (P j) = _
      rw [idealOperatorRank_eq (hfin j), hrank]
    exact (not_lt_of_ge hLU') (hsmall.trans_eq (hLU.trans hUrank).symm)
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hnot
  let z : U := x - y
  have hzero : L z = 0 := by rw [map_sub, hxy, sub_self]
  have hnz : (z : X) ≠ 0 := fun hh =>
    hne (sub_eq_zero.mp (Subtype.ext hh : z = 0))
  have hnorm : 0 < ‖(z : X)‖ := norm_pos_iff.mpr hnz
  have hRz : R (z : X) = 0 := hzero
  have heval := ContinuousLinearMap.le_opNorm (idealBlockSum P (prefixIndices α) - R) (z : X)
  change ‖idealBlockSum P (prefixIndices α) (z : X) - R (z : X)‖ ≤ _ at heval
  rw [idealBlockSum_on_range P hP hidem horth hjα z.property, hRz, sub_zero,
    norm_smul, RCLike.norm_ofReal, abs_of_pos (idealBlockWeight_pos j)] at heval
  have hlarge := le_of_mul_le_mul_right heval hnorm
  have hjC : C < (j : ℝ) + 1 := by
    have : (N : ℝ) ≤ j := Nat.cast_le.mpr ((le_max_right m N).trans hj)
    linarith
  have hratio : C / ((j : ℝ) + 1) < 1 := (div_lt_iff₀ (by positivity)).2 (by simpa using hjC)
  have hlt : C * (idealBlockWeight j / ((j : ℝ) + 1)) < idealBlockWeight j := by
    calc
      _ = (C / ((j : ℝ) + 1)) * idealBlockWeight j := by ring
      _ < 1 * idealBlockWeight j := mul_lt_mul_of_pos_right hratio (idealBlockWeight_pos j)
      _ = _ := one_mul _
  exact (not_lt_of_ge hlarge) (hdist.trans_lt hlt)

/-- The almost-disjoint diagonal operators give distinct ideals in the strict
interval for all subfamilies of a continuum-sized family. -/
theorem exists_idealInterval_embedding [CompleteSpace X] (hinf : ¬ FiniteDimensional 𝕜 X) :
    Nonempty ((Set Branch) ↪ {I : Submodule 𝕜 (Operators 𝕜 X) // Current.InIdealInterval I}) := by
  classical
  obtain ⟨P, hidem, hfin, hrank, horth, hP⟩ :=
    exists_disjoint_projections hinf idealBlockRank idealBlockRank_pos
  let g (α : Branch) := idealBlockSum P (prefixIndices α)
  let J := idealBlockGenerated P
  have hmem (α : Branch) (F : Set Branch) : g α ∈ J F ↔ α ∈ F := by
    constructor
    · intro h
      by_contra hn
      exact idealBlockSum_not_mem_generated P hfin hrank hP hidem horth hn h
    · intro h
      exact Submodule.subset_span (Or.inr ⟨α, h, 1, 1, by simp [g]⟩)
  have hnonfinite (α : Branch) : ¬ IsFiniteRank (g α) := by
    intro h
    exact (hmem α ∅).mp (Submodule.subset_span (Or.inl h))
  let headFalse (α : Branch) : Branch := fun n =>
    match n with
    | 0 => false
    | n + 1 => α n
  have hemb : Function.Injective headFalse := by
    intro α β h
    funext n
    exact congrFun h (n + 1)
  let included : Branch := fun _ => true
  let excluded : Branch := fun n => n == 0
  have hne : excluded ≠ included := by
    intro h
    have := congrFun h 1
    contradiction
  have hhead_ne (α : Branch) : headFalse α ≠ excluded := by
    intro h
    have := congrFun h 0
    contradiction
  have hincluded_ne (α : Branch) : headFalse α ≠ included := by
    intro h
    have := congrFun h 0
    contradiction
  let F (s : Set Branch) := insert included (headFalse '' s)
  have hF (s : Set Branch) (α : Branch) : headFalse α ∈ F s ↔ α ∈ s := by
    constructor
    · rintro (h | ⟨β, hβ, he⟩)
      · exact (hincluded_ne α h).elim
      · exact hemb he ▸ hβ
    · intro h
      exact Set.mem_insert_of_mem _ ⟨α, h, rfl⟩
  have hinterval (s : Set Branch) : Current.InIdealInterval (J (F s)) := by
    refine ⟨idealBlockGenerated_isTwoSided P _, ?_, ?_⟩
    · refine lt_of_le_not_ge (fun _ h => Submodule.subset_span (Or.inl h)) ?_
      intro h
      exact hnonfinite included (h ((hmem _ _).2 (Set.mem_insert _ _)))
    · refine lt_of_le_not_ge (fun _ h => idealBlockGenerated_le_approximable P hfin hP _ h) ?_
      intro h
      have hout : excluded ∉ F s := by
        rintro (h | ⟨α, _, he⟩)
        · exact hne h
        · exact hhead_ne α he
      exact hout ((hmem _ _).1 (h (idealBlockSum_isApproximable P hfin hP (prefixIndices excluded))))
  refine ⟨⟨fun s => ⟨J (F s), hinterval s⟩, ?_⟩⟩
  intro s t h
  have heq : J (F s) = J (F t) := congrArg Subtype.val h
  ext α
  rw [← hF s α, ← hF t α, ← hmem (headFalse α) (F s), ← hmem (headFalse α) (F t), heq]

end ScalarPlusNuclear.Proofs
