import ScalarPlusNuclear.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

noncomputable section

open Filter Topology

namespace ScalarPlusNuclear.Proofs

variable {𝕜 E F : Type} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A finite sum of rank-one operators has range in the span of its output vectors. -/
theorem isFiniteRank_sum_smulRight {ι : Type} (s : Finset ι)
    (f : ι → Dual 𝕜 E) (y : ι → F) :
    IsFiniteRank (∑ i ∈ s, (f i).smulRight (y i)) := by
  let U := Submodule.span 𝕜 (y '' (s : Set ι))
  have hU : FiniteDimensional 𝕜 U :=
    FiniteDimensional.span_of_finite 𝕜 (s.finite_toSet.image y)
  have hrange : LinearMap.range (∑ i ∈ s, (f i).smulRight (y i)).toLinearMap ≤ U := by
    rintro x ⟨z, rfl⟩
    change (∑ i ∈ s, (f i).smulRight (y i)) z ∈ U
    rw [sum_apply]
    exact U.sum_mem fun i hi => U.smul_mem _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  unfold IsFiniteRank
  exact FiniteDimensional.of_injective (Submodule.inclusion hrange)
    (Submodule.inclusion_injective hrange)

theorem isNuclear_isApproximable {T : E →L[𝕜] F} (h : IsNuclear T) : IsApproximable T := by
  obtain ⟨f, y, -, hsum⟩ := h
  exact mem_closure_of_tendsto hsum (Eventually.of_forall fun s => isFiniteRank_sum_smulRight s f y)

theorem isFiniteRank_isCompactOperator {T : E →L[𝕜] F} (h : IsFiniteRank T) :
    IsCompactOperator T := by
  let U := LinearMap.range T.toLinearMap
  have : FiniteDimensional 𝕜 U := h
  exact (isCompactOperator_id_iff_finiteDimensional (𝕜 := 𝕜)).2
    (show FiniteDimensional 𝕜 U from inferInstance) |>.comp_clm T.rangeRestrict
      |>.clm_comp U.subtypeL

theorem isApproximable_isCompactOperator [CompleteSpace F] {T : E →L[𝕜] F}
    (h : IsApproximable T) : IsCompactOperator T := by
  have hsubset : {S : E →L[𝕜] F | IsFiniteRank S} ⊆ {S | IsCompactOperator S} :=
    fun _ hS => isFiniteRank_isCompactOperator hS
  exact closure_minimal hsubset isClosed_setOfPred_isCompactOperator h

theorem isNuclear_isCompactOperator [CompleteSpace F] {T : E →L[𝕜] F}
    (h : IsNuclear T) : IsCompactOperator T :=
  isApproximable_isCompactOperator (isNuclear_isApproximable h)

theorem isNuclear_add {S T : E →L[𝕜] F} (hS : IsNuclear S) (hT : IsNuclear T) :
    IsNuclear (S + T) := by
  obtain ⟨f, x, hs, hsumS⟩ := hS
  obtain ⟨g, y, ht, hsumT⟩ := hT
  let h := Sum.elim f g
  let z := Sum.elim x y
  let e := Equiv.natSumNatEquivNat.symm
  have hn : Summable (fun i : ℕ ⊕ ℕ => ‖h i‖ * ‖z i‖) :=
    Summable.sum _ hs ht
  have hsum : HasSum (fun i : ℕ ⊕ ℕ => (h i).smulRight (z i)) (S + T) :=
    HasSum.sum hsumS hsumT
  exact ⟨h ∘ e, z ∘ e, (e.hasSum_iff.mpr hn.hasSum).summable, e.hasSum_iff.mpr hsum⟩

theorem isNuclear_smul {T : E →L[𝕜] F} (c : 𝕜) (hT : IsNuclear T) : IsNuclear (c • T) := by
  obtain ⟨f, y, h, hsum⟩ := hT
  refine ⟨f, fun i => c • y i, ?_, ?_⟩
  · simpa only [norm_smul, mul_left_comm] using h.mul_left ‖c‖
  · refine (hsum.const_smul c).congr_fun (fun i => ?_)
    ext x
    exact smul_comm (f i x) c (y i)

end ScalarPlusNuclear.Proofs
