import ScalarPlusNuclear.Current
import ScalarPlusNuclear.Proofs.SectionNineIdeals
import Mathlib.Analysis.Normed.Ring.Units

noncomputable section

namespace ScalarPlusNuclear.Proofs

open Set

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Closure preserves both multiplication invariances, and the closure of a
proper algebraic ideal still excludes the identity. -/
theorem current_nontrivialClosedIdeal_topologicalClosure [CompleteSpace X]
    {I : Submodule 𝕜 (Operators 𝕜 X)} (hmul : Current.IsTwoSidedIdeal I)
    (hbot : I ≠ ⊥) (htop : I ≠ ⊤) : NontrivialClosedIdeal I.topologicalClosure := by
  have hunit (T : Operators 𝕜 X) (hT : T ∈ I) : ¬ IsUnit T := by
    rintro ⟨u, rfl⟩
    have hOne : (1 : Operators 𝕜 X) ∈ I := by
      simpa using (hmul (↑u⁻¹) (↑u) hT).1
    apply htop
    apply top_unique
    intro A _
    simpa only [mul_one] using (hmul A 1 hOne).1
  have hclosed : IsClosed {T : Operators 𝕜 X | ¬ IsUnit T} := Units.isOpen.isClosed_compl
  have hsubset : closure (I : Set (Operators 𝕜 X)) ⊆ {T | ¬ IsUnit T} :=
    closure_minimal hunit hclosed
  refine ⟨?_, ?_, isClosed_closure, ?_⟩
  · intro h
    exact hbot (le_bot_iff.mp (h ▸ I.le_topologicalClosure))
  · intro h
    have hOne : (1 : Operators 𝕜 X) ∈ I.topologicalClosure := h ▸ Submodule.mem_top
    exact hsubset hOne isUnit_one
  · intro A B hB
    exact ⟨map_mem_closure (f := fun T => A * T) (continuous_const_mul A) hB
        (fun T hT => (hmul A T hT).1),
      map_mem_closure (f := fun T => T * A) (continuous_mul_const A) hB
        (fun T hT => (hmul A T hT).2)⟩

theorem current_proposition51 {𝕜 : Type} [RCLike 𝕜] : Current.Proposition51 𝕜 := by
  intro X _ _ _ hX
  obtain ⟨heq, ⟨K, hK, hCompact, hUnique⟩, hBounds, hCAP⟩ := proposition91 (𝕜 := 𝕜) X hX.2
  have hNuclear (T : Operators 𝕜 X) : T ∈ K ↔ IsNuclear T :=
    (hCompact T).trans (heq T).2
  refine ⟨heq, ?_, ⟨K, hK, hNuclear, hUnique⟩, hBounds, hCAP⟩
  intro I hmul hbot htop
  have hClosure := hUnique I.topologicalClosure
    (current_nontrivialClosedIdeal_topologicalClosure hmul hbot htop)
  ext T
  change T ∈ I.topologicalClosure ↔ IsNuclear T
  exact hClosure ▸ hNuclear T

/-- A nuclear factor on either side of an algebraic product of length r
produces a product in the next nuclear power. -/
theorem current_mul_mem_nuclearPower_succ {r : ℕ} {A B : Operators 𝕜 X}
    (hA : IsNuclear A) (hB : B ∈ Current.NuclearPower 𝕜 X r) :
    A * B ∈ Current.NuclearPower 𝕜 X (r + 1) ∧
      B * A ∈ Current.NuclearPower 𝕜 X (r + 1) := by
  let N := Current.NuclearPower 𝕜 X (r + 1)
  apply Submodule.span_induction (p := fun B _ => A * B ∈ N ∧ B * A ∈ N) ?_ ?_ ?_ ?_ hB
  · rintro B ⟨L, hlen, hall, hprod⟩
    subst B
    constructor
    · exact Submodule.subset_span ⟨A :: L, by simp [hlen], fun T hT =>
        (List.mem_cons.mp hT).elim (fun h => h.symm ▸ hA) (hall T), List.prod_cons⟩
    · exact Submodule.subset_span ⟨L ++ [A], by simp [hlen], fun T hT =>
        (List.mem_append.mp hT).elim (hall T) (fun h => (List.mem_singleton.mp h).symm ▸ hA),
        by simp⟩
  · simp [N]
  · intro B C _ _ hB hC
    exact ⟨by simpa only [mul_add] using N.add_mem hB.1 hC.1,
      by simpa only [add_mul] using N.add_mem hB.2 hC.2⟩
  · intro c B _ hB
    exact ⟨by simpa only [mul_smul_comm] using N.smul_mem c hB.1,
      by simpa only [smul_mul_assoc] using N.smul_mem c hB.2⟩

theorem current_corollary55 {𝕜 : Type} [RCLike 𝕜] : Current.Corollary55 𝕜 := by
  intro X _ _ _ hX r _ I hL hU A B hB
  obtain ⟨a, ha⟩ := hX.2.2 A
  change IsNuclear (A - a • (1 : Operators 𝕜 X)) at ha
  have hP := current_mul_mem_nuclearPower_succ ha (hU hB)
  have hleft : (A - a • 1) * B + a • B = A * B := by rw [sub_mul, smul_mul_assoc, one_mul, sub_add_cancel]
  have hright : B * (A - a • 1) + a • B = B * A := by rw [mul_sub, mul_smul_comm, mul_one, sub_add_cancel]
  exact ⟨hleft ▸ I.add_mem (hL hP.1) (I.smul_mem a hB),
    hright ▸ I.add_mem (hL hP.2) (I.smul_mem a hB)⟩

end ScalarPlusNuclear.Proofs
