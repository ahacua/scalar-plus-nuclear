import ScalarPlusNuclear.Main
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Analysis.Normed.Module.Completion

noncomputable section

open UniformSpace

namespace ScalarPlusNuclear.Proofs

/-- The normed direct limit and its completion retain every given isometric inclusion. -/
theorem exists_isometric_completion {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (E : ι → Space ℝ)
    (f : ∀ i j, i ≤ j → (E i).carrier →ₗᵢ[ℝ] (E j).carrier)
    [DirectedSystem (fun i => (E i).carrier) (fun i j h => f i j h)] :
    ∃ (X : Space ℝ) (I : ∀ i, (E i).carrier →ₗᵢ[ℝ] X.carrier),
      (∀ i j h x, I j (f i j h x) = I i x) ∧
      Dense {z : X.carrier | ∃ i x, I i x = z} := by
  let G := fun i => (E i).carrier
  let A := DirectLimit G f
  let inc := DirectLimit.Module.of ℝ ι G f
  let normA : A → ℝ := DirectLimit.lift f (fun _ x => ‖x‖)
    (fun i j h x => ((f i j h).norm_map x).symm)
  let _ : Norm A := ⟨normA⟩
  have hnorm (i : ι) (x : G i) : ‖inc i x‖ = ‖x‖ := rfl
  have hcore : NormedSpace.Core ℝ A := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro z
      refine DirectLimit.induction f (fun i x => ?_) z
      change 0 ≤ ‖inc i x‖
      simpa only [hnorm] using norm_nonneg x
    · intro a z
      refine DirectLimit.induction f (fun i x => ?_) z
      change ‖a • inc i x‖ = ‖a‖ * ‖inc i x‖
      rw [← map_smul, hnorm, hnorm, norm_smul]
    · intro z w
      refine DirectLimit.induction₂ f (fun i x y => ?_) z w
      change ‖inc i x + inc i y‖ ≤ ‖inc i x‖ + ‖inc i y‖
      rw [← map_add, hnorm, hnorm, hnorm]
      exact norm_add_le x y
    · intro z
      refine DirectLimit.induction f (fun i x => ?_) z
      change ‖inc i x‖ = 0 ↔ inc i x = 0
      rw [hnorm, norm_eq_zero]
      refine ⟨fun h => h ▸ map_zero _, ?_⟩
      intro h
      have h' : ‖inc i x‖ = 0 := by
        rw [h, ← (inc i).map_zero, hnorm, norm_zero]
      exact norm_eq_zero.mp (hnorm i x ▸ h')
  let _ := NormedAddCommGroup.ofCore hcore
  let _ := NormedSpace.ofCore hcore
  let X : Space ℝ := { carrier := Completion A }
  let inA (i : ι) : (E i).carrier →ₗᵢ[ℝ] A := ⟨inc i, hnorm i⟩
  let I (i : ι) : (E i).carrier →ₗᵢ[ℝ] X.carrier := (Completion.toComplₗᵢ).comp (inA i)
  refine ⟨X, I, ?_, ?_⟩
  · intro i j h x
    change (↑(inc j (f i j h x)) : Completion A) = ↑(inc i x)
    rw [show inc j (f i j h x) = inc i x from DirectLimit.Module.of_f]
  · apply Completion.denseRange_coe.mono
    rintro _ ⟨z, rfl⟩
    refine DirectLimit.induction f (fun i x => ?_) z
    exact ⟨i, x, rfl⟩

end ScalarPlusNuclear.Proofs
