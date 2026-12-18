import ScalarPlusNuclear.Current
import ScalarPlusNuclear.Proofs.IdealCardinalityBlocks
import ScalarPlusNuclear.Proofs.PowerCardinality

noncomputable section

open Cardinal TopologicalSpace

namespace ScalarPlusNuclear.Proofs

/-- Once the algebraic ideal interval contains an embedded power set of the
branches, separability determines the total number of both kinds of ideals. -/
theorem currentProposition54_of_embedding {𝕜 : Type} [RCLike 𝕜]
    (hEmbed : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
      ¬ FiniteDimensional 𝕜 X →
      Nonempty ((Set Branch) ↪ {I : Submodule 𝕜 (Operators 𝕜 X) // Current.InIdealInterval I})) :
    ScalarPlusNuclear.Current.Proposition54 𝕜 := by
  intro X _ _ _ _ hX
  let AllIdeals := {I : Submodule 𝕜 (Operators 𝕜 X) // Current.IsTwoSidedIdeal I}
  let Interval := {I : Submodule 𝕜 (Operators 𝕜 X) // Current.InIdealInterval I}
  obtain ⟨e⟩ := hEmbed X hX
  have hLow : 2 ^ Cardinal.continuum ≤ #Interval := by
    rw [← branch_cardinality, ← Cardinal.mk_set]
    exact Cardinal.mk_le_of_injective e.injective
  have hInc : #Interval ≤ #AllIdeals := by
    apply Cardinal.mk_le_of_injective (f := fun I : Interval => (⟨I.val, I.property.1⟩ : AllIdeals))
    intro I J h
    exact Subtype.ext (congrArg (fun K : AllIdeals => K.val) h)
  have hHigh : #AllIdeals ≤ 2 ^ Cardinal.continuum := by
    calc
      #AllIdeals ≤ #(Set (Operators 𝕜 X)) := by
        apply Cardinal.mk_le_of_injective (f := fun I : AllIdeals => (I.val : Set (Operators 𝕜 X)))
        intro I J h
        exact Subtype.ext (SetLike.coe_injective h)
      _ = 2 ^ #(Operators 𝕜 X) := Cardinal.mk_set
      _ ≤ 2 ^ Cardinal.continuum :=
        Cardinal.power_le_power_left (by simp) (operators_mk_le_continuum 𝕜 X)
  refine ⟨le_antisymm hHigh (hLow.trans hInc), le_antisymm (hInc.trans hHigh) hLow, ?_⟩
  intro I hI
  have hClosure : closure (I : Set (Operators 𝕜 X)) = {T | IsApproximable T} := by
    apply le_antisymm
    · exact closure_minimal hI.2.2.le isClosed_closure
    · exact closure_mono hI.2.1.le
  refine ⟨fun hClosed => ?_, hClosure⟩
  rw [hClosed.closure_eq] at hClosure
  exact (ne_of_lt hI.2.2) hClosure

theorem currentProposition54 {𝕜 : Type} [RCLike 𝕜] : ScalarPlusNuclear.Current.Proposition54 𝕜 :=
  currentProposition54_of_embedding fun _ _ _ _ hX => exists_idealInterval_embedding hX

end ScalarPlusNuclear.Proofs
