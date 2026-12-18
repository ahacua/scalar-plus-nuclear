import ScalarPlusNuclear.Current
import ScalarPlusNuclear.Proofs.Commutators
import ScalarPlusNuclear.Proofs.TraceBlockStep

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem currentProposition58 : Current.Proposition58 𝕜 := by
  intro X _ _ _ hX
  refine ⟨fun T hT => ⟨finiteRank_trace_zero_of_sumOfCommutators hX.2 hT,
    finiteRank_sumOfCommutators_of_trace_zero hT⟩, fun P hP => ?_⟩
  exact rankOneProjection_not_sumOfCommutators_of_trace_necessity
    (fun _ hT => finiteRank_trace_zero_of_sumOfCommutators hX.2 hT) hP

private theorem sumOfCommutators_add {S T : Operators 𝕜 X}
    (hS : IsSumOfCommutators S) (hT : IsSumOfCommutators T) :
    IsSumOfCommutators (S + T) := by
  obtain ⟨m, A, B, rfl⟩ := hS
  obtain ⟨n, C, D, rfl⟩ := hT
  refine ⟨m + n, Fin.addCases A C, Fin.addCases B D, ?_⟩
  rw [Fin.sum_univ_add]
  simp

private theorem sumOfCommutators_smul {T : Operators 𝕜 X}
    (a : 𝕜) (hT : IsSumOfCommutators T) : IsSumOfCommutators (a • T) := by
  obtain ⟨m, A, B, rfl⟩ := hT
  refine ⟨m, fun i => a • A i, B, ?_⟩
  simp only [Finset.smul_sum, smul_sub, smul_mul_assoc, mul_smul_comm]

theorem current_mem_commutatorSpan_iff (T : Operators 𝕜 X) :
    T ∈ Current.CommutatorSpan 𝕜 X ↔ IsSumOfCommutators T := by
  constructor
  · intro hT
    refine Submodule.span_induction (p := fun S _ => IsSumOfCommutators S) ?_ ?_ ?_ ?_ hT
    · rintro S ⟨A, B, rfl⟩
      exact ⟨1, fun _ => A, fun _ => B, by simp⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    · exact fun _ _ _ _ hS hT => sumOfCommutators_add hS hT
    · exact fun a _ _ hS => sumOfCommutators_smul a hS
  · rintro ⟨n, A, B, rfl⟩
    exact (Current.CommutatorSpan 𝕜 X).sum_mem
      (fun i _ => Submodule.subset_span ⟨A i, B i, rfl⟩)

private theorem product_mem_nuclearPower_two {S T : Operators 𝕜 X}
    (hS : IsNuclear S) (hT : IsNuclear T) :
    S * T ∈ Current.NuclearPower 𝕜 X 2 := by
  apply Submodule.subset_span
  exact ⟨[S, T], by simp, by simpa using And.intro hS hT, by simp⟩

theorem current_commutatorSpan_le_nuclearPower_two (hX : SectionNineHypotheses 𝕜 X) :
    Current.CommutatorSpan 𝕜 X ≤ Current.NuclearPower 𝕜 X 2 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨U, V, rfl⟩
  obtain ⟨a, ha⟩ := hX.2 U
  obtain ⟨b, hb⟩ := hX.2 V
  let U' := U - a • (1 : Operators 𝕜 X)
  let V' := V - b • (1 : Operators 𝕜 X)
  have he : U' * V' - V' * U' = U * V - V * U := by
    simp only [U', V', mul_sub, sub_mul, smul_sub, smul_mul_assoc, mul_smul_comm,
      mul_one, one_mul, smul_smul, mul_comm b a]
    abel
  rw [← he]
  exact (Current.NuclearPower 𝕜 X 2).sub_mem
    (product_mem_nuclearPower_two ha hb) (product_mem_nuclearPower_two hb ha)

private theorem finiteRankTrace_add_current {S T : Operators 𝕜 X}
    (hS : IsFiniteRank S) (hT : IsFiniteRank T) :
    FiniteRankTrace (S + T) (isFiniteRank_add hS hT) =
      FiniteRankTrace S hS + FiniteRankTrace T hT := by
  let W := LinearMap.range S.toLinearMap ⊔ LinearMap.range T.toLinearMap
  let : FiniteDimensional 𝕜 (LinearMap.range S.toLinearMap) := hS
  let : FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap) := hT
  let : FiniteDimensional 𝕜 W := inferInstance
  have hSW : LinearMap.range S.toLinearMap ≤ W := le_sup_left
  have hTW : LinearMap.range T.toLinearMap ≤ W := le_sup_right
  have hSTW : LinearMap.range (S + T).toLinearMap ≤ W :=
    LinearMap.range_add_le S.toLinearMap T.toLinearMap
  have happly :
      (Submodule.inclusion hSTW).comp ((S + T).toLinearMap.rangeRestrict.comp W.subtype) =
      (Submodule.inclusion hSW).comp (S.toLinearMap.rangeRestrict.comp W.subtype) +
      (Submodule.inclusion hTW).comp (T.toLinearMap.rangeRestrict.comp W.subtype) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl
  rw [finiteRankTrace_on_superspace (isFiniteRank_add hS hT) W hSTW,
    finiteRankTrace_on_superspace hS W hSW, finiteRankTrace_on_superspace hT W hTW, happly, map_add]

/-- Small finite-rank trace corrections make every finite-rank operator a norm
limit of finite sums of commutators. -/
theorem current_finiteRank_mem_closure_commutatorSpan (hX : ¬ FiniteDimensional 𝕜 X)
    {T : Operators 𝕜 X} (hT : IsFiniteRank T) :
    T ∈ closure (Current.CommutatorSpan 𝕜 X : Set (Operators 𝕜 X)) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let c := FiniteRankTrace T hT
  obtain ⟨A, hA, hTrace, hnorm⟩ := exists_finiteRank_trace_one_norm_le hX
    (show 0 < ε / (‖c‖ + 1) by positivity)
  let B := T + (-c) • A
  have hB : IsFiniteRank B := isFiniteRank_add hT (isFiniteRank_smul hA (-c))
  have hTrB : FiniteRankTrace B hB = 0 := by
    change FiniteRankTrace (T + (-c) • A) _ = 0
    rw [finiteRankTrace_add_current hT (isFiniteRank_smul hA (-c)),
      finiteRankTrace_smul (-c) hA, hTrace, mul_one]
    exact add_neg_cancel c
  refine ⟨B, (current_mem_commutatorSpan_iff B).mpr
    (finiteRank_sumOfCommutators_of_trace_zero hB hTrB), ?_⟩
  rw [dist_eq_norm, show T - B = c • A by simp [B]]
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left hnorm (norm_nonneg c)).trans_lt ?_
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

theorem currentCommutatorFacts : Current.CommutatorFacts 𝕜 := by
  intro X _ _ _ hX
  refine ⟨current_mem_commutatorSpan_iff, current_commutatorSpan_le_nuclearPower_two hX.2,
    fun P hP => ?_⟩
  apply closure_mono (s := (Current.CommutatorSpan 𝕜 X : Set (Operators 𝕜 X))) ?_
    (current_finiteRank_mem_closure_commutatorSpan hX.2.1 (isFiniteRank_of_rankOneProjection hP))
  exact fun T hT => (current_mem_commutatorSpan_iff T).mp hT

end ScalarPlusNuclear.Proofs
