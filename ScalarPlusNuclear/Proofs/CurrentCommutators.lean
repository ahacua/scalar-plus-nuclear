import ScalarPlusNuclear.Proofs.CurrentCommutatorSpan
import ScalarPlusNuclear.Proofs.CurrentSharpPowers
import ScalarPlusNuclear.Proofs.PowerQuotients

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

theorem current_closure_commutatorSpan (hX : SectionNineHypotheses 𝕜 X) :
    closure (Current.CommutatorSpan 𝕜 X : Set (Operators 𝕜 X)) = {T | IsNuclear T} := by
  have hK : Current.CommutatorSpan 𝕜 X ≤ compactEndomorphisms 𝕜 X := by
    refine (current_commutatorSpan_le_nuclearPower_two hX).trans ?_
    rw [current_nuclearPower_eq_compactPower hX]
    exact compactPower_subset_compact (by decide)
  apply Set.Subset.antisymm
  · intro T hT
    exact isCompactOperator_isNuclear hX
      (closure_minimal hK isClosed_setOfPred_isCompactOperator hT)
  · intro T hT
    have ha : IsApproximable T := isNuclear_isApproximable hT
    exact closure_minimal (fun _ hS => current_finiteRank_mem_closure_commutatorSpan hX.1 hS)
      isClosed_closure ha

omit [CompleteSpace X] in
private theorem current_quotientDimension_antitone
    (U V W : Submodule 𝕜 (Operators 𝕜 X)) (h : V ≤ W) :
    QuotientDimension U W ≤ QuotientDimension U V := by
  let p := V.comap U.subtype
  let q := W.comap U.subtype
  let f := p.mapQ q (LinearMap.id : U →ₗ[𝕜] U) (fun _ hx => h hx)
  apply f.rank_le_of_surjective
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective q y
  exact ⟨Submodule.Quotient.mk x, rfl⟩

theorem currentCorollary59_of_powerQuotients (hPower : PowerQuotients 𝕜) : Current.Corollary59 𝕜 := by
  intro X _ _ _ hX
  let : TopologicalSpace.SeparableSpace X := hX.1
  let C := Current.CommutatorSpan 𝕜 X
  let N := Current.NuclearPower 𝕜 X 1
  let N₂ := Current.NuclearPower 𝕜 X 2
  have hC2 : C ≤ N₂ := current_commutatorSpan_le_nuclearPower_two hX.2
  have h21 : N₂ ≤ N := by
    simpa only [N₂, N, current_nuclearPower_eq_compactPower hX.2] using
      (compactPower_succ_le (𝕜 := 𝕜) (X := X) (r := 1) (by decide))
  refine ⟨current_nuclearPower_mem_one_iff hX.2, hC2.trans h21,
    current_closure_commutatorSpan hX.2, ?_⟩
  apply le_antisymm (powerQuotientDimension_le_continuum N C)
  have hLower : Cardinal.continuum ≤ QuotientDimension N N₂ := by
    simpa only [N₂, N, current_nuclearPower_eq_compactPower hX.2] using
      (hPower X hX.2 1 (by decide)).2.2.1
  exact hLower.trans (current_quotientDimension_antitone N C N₂ hC2)

theorem currentCorollary59Real : Current.Corollary59 ℝ :=
  currentCorollary59_of_powerQuotients theorem93.1.1

theorem currentCorollary59Complex : Current.Corollary59 ℂ :=
  currentCorollary59_of_powerQuotients theorem93.2.1

end ScalarPlusNuclear.Proofs
