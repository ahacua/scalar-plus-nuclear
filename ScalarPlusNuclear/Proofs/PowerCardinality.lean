import ScalarPlusNuclear.Proofs.TreeSchedule
import ScalarPlusNuclear.Consequences
import Mathlib.Analysis.Real.Cardinality

noncomputable section

open Cardinal TopologicalSpace

namespace ScalarPlusNuclear.Proofs

theorem branch_cardinality : #Branch = Cardinal.continuum := by
  change #(ℕ → Bool) = _
  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_bool, Cardinal.mk_nat]
  rfl

/-- One natural number for each positive-length prefix of a branch. -/
def prefixIndices (α : Branch) : Set ℕ :=
  Set.range (fun n : ℕ => treeQuotientIndex α (n + 1) 1 0)

private theorem prefix_slot_scheduled (n : ℕ) : Scheduled (n + 1) 1 0 :=
  ⟨Nat.one_pos, Nat.succ_le_succ (Nat.zero_le n), Nat.succ_pos n⟩

theorem prefixIndices_infinite (α : Branch) : (prefixIndices α).Infinite := by
  apply Set.infinite_range_of_injective
  intro n m h
  have he := (treeQuotientIndex_eq_iff α α (prefix_slot_scheduled n)
    (prefix_slot_scheduled m)).1 h
  exact Nat.succ_inj.mp he.1

theorem prefixIndices_inter_finite {α β : Branch} (h : α ≠ β) :
    (prefixIndices α ∩ prefixIndices β).Finite := by
  classical
  obtain ⟨l, hl⟩ : ∃ l, α l ≠ β l := by
    by_contra! hn
    exact h (funext hn)
  let s := (Finset.range (l + 1)).image (fun n => treeQuotientIndex α (n + 1) 1 0)
  apply s.finite_toSet.subset
  rintro _ ⟨⟨n, rfl⟩, ⟨m, hm⟩⟩
  have hpre := ((treeQuotientIndex_eq_iff α β (prefix_slot_scheduled n)
    (prefix_slot_scheduled m)).1 hm.symm).2.2.2
  have hn : n < l + 1 := by
    by_contra! hn
    exact hl (hpre l (by omega))
  exact Finset.mem_image.2 ⟨n, Finset.mem_range.2 hn, rfl⟩

private theorem metric_mk_le_continuum (X : Type) [MetricSpace X] [Nonempty X]
    [SeparableSpace X] : #X ≤ Cardinal.continuum := by
  let φ := fun (x : X) (n : ℕ) => dist x (denseSeq X n)
  have hinj : Function.Injective φ := by
    intro x y he
    have hd : (fun z => dist x z) = fun z => dist y z :=
      (denseRange_denseSeq X).equalizer (by fun_prop) (by fun_prop) he
    have hz := congrFun hd y
    exact dist_eq_zero.mp (hz.trans (dist_self y))
  calc
    #X ≤ #(ℕ → ℝ) := Cardinal.mk_le_of_injective hinj
    _ = Cardinal.continuum := by
      rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_real,
        Cardinal.mk_nat, Cardinal.continuum_power_aleph0]

theorem operators_mk_le_continuum (𝕜 X : Type) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [SeparableSpace X] :
    #(Operators 𝕜 X) ≤ Cardinal.continuum := by
  let φ := fun (T : Operators 𝕜 X) (n : ℕ) => T (denseSeq X n)
  have hinj : Function.Injective φ := by
    intro T S he
    exact DFunLike.coe_injective (denseRange_denseSeq X |>.equalizer
      T.continuous S.continuous he)
  calc
    #(Operators 𝕜 X) ≤ #(ℕ → X) := Cardinal.mk_le_of_injective hinj
    _ ≤ Cardinal.continuum := by
      rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat,
        ← Cardinal.continuum_power_aleph0]
      exact Cardinal.power_le_power_right (metric_mk_le_continuum X)

theorem powerQuotientDimension_le_continuum {𝕜 X : Type} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [SeparableSpace X]
    (U V : Submodule 𝕜 (Operators 𝕜 X)) :
    QuotientDimension U V ≤ Cardinal.continuum := by
  calc
    QuotientDimension U V ≤ #(↥U ⧸ V.comap U.subtype) := rank_le_card _ _
    _ ≤ #↥U := Cardinal.mk_le_of_surjective (Submodule.Quotient.mk_surjective _)
    _ ≤ #(Operators 𝕜 X) := Cardinal.mk_le_of_injective Subtype.val_injective
    _ ≤ Cardinal.continuum := operators_mk_le_continuum 𝕜 X

end ScalarPlusNuclear.Proofs
