import ScalarPlusNuclear.Proofs.FiniteRankCommutators
import ScalarPlusNuclear.Proofs.FiniteRankHilbertTrace

noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Uniform boundedness of the traces on all finite-dimensional invariant subspaces. -/
def InvariantTraceBounded (T : Operators 𝕜 X) : Prop :=
  ∃ C : ℝ, ∀ (W : Submodule 𝕜 X) [FiniteDimensional 𝕜 W]
    (hW : ∀ x ∈ W, T x ∈ W), ‖LinearMap.trace 𝕜 W (T.toLinearMap.restrict hW)‖ ≤ C

theorem invariantTraceBounded_of_hilbertFactorization {H G ι κ : Type}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
    (b : HilbertBasis ι 𝕜 H) (c : HilbertBasis κ 𝕜 G)
    (P : H →L[𝕜] X) (A : G →L[𝕜] H) (C : X →L[𝕜] G)
    (hA : Summable fun j => ‖A (c j)‖ ^ 2) (hB : Summable fun i => ‖C (P (b i))‖ ^ 2) :
    InvariantTraceBounded (P.comp (A.comp C)) := by
  let Q := A.comp C
  let T := P.comp Q
  let B := C.comp P
  refine ⟨(∑' j, ‖A (c j)‖ ^ 2) + ∑' i, ‖B (b i)‖ ^ 2, ?_⟩
  intro W _ hW
  let I := Q.toLinearMap.comp W.subtype
  let M := LinearMap.range I
  have : FiniteDimensional 𝕜 M := LinearMap.finiteDimensional_range I
  have hM (m : M) : P m ∈ W := by
    obtain ⟨w, hw⟩ := m.property
    change Q w = (m : H) at hw
    rw [← hw]
    exact hW (w : X) w.property
  let u : W →ₗ[𝕜] M := I.rangeRestrict
  let v : M →ₗ[𝕜] W := (P.toLinearMap.comp M.subtype).codRestrict W hM
  have hvu : v.comp u = T.toLinearMap.restrict hW := by
    ext w
    rfl
  let A' := M.starProjection.comp A
  let R := A'.comp B
  have hRRange : LinearMap.range R.toLinearMap ≤ M := by
    rintro _ ⟨x, rfl⟩
    exact M.starProjection_apply_mem _
  have hR : IsFiniteRank R :=
    FiniteDimensional.of_injective (Submodule.inclusion hRRange) (Submodule.inclusion_injective hRRange)
  have hRR (m : M) : R m = (u (v m) : H) := by
    change M.starProjection (Q (P m)) = Q (P m)
    exact M.starProjection_eq_self_iff.mpr (u (v m)).property
  have hRtrace : FiniteRankTrace R hR = LinearMap.trace 𝕜 M (u.comp v) := by
    rw [finiteRankTrace_on_superspace hR M hRRange]
    congr 1
    ext m
    exact hRR m
  have hControl (j : κ) : ‖A' (c j)‖ ^ 2 ≤ ‖A (c j)‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (M.norm_starProjection_apply_le _)
  have hA' := hA.of_nonneg_of_le (fun _ => sq_nonneg _) hControl
  let E := ContinuousLinearMap.id 𝕜 H
  have hER : E.comp R = R := rfl
  have hRE : R.comp E = A'.comp B := rfl
  have hERfin : IsFiniteRank (E.comp R) := hER.symm ▸ hR
  have hdiag := finiteRankTrace_eq_hilbert_diagonal_of_comp b c E R A' B hA' hB hERfin hRE
  have htrace : FiniteRankTrace R hR = ∑' i, ⟪b i, A' (B (b i))⟫_𝕜 := hdiag
  rw [← hvu, LinearMap.trace_comp_comm' u v, ← hRtrace, htrace]
  exact (hilbertSchmidt_diagonal_trace_norm_le b c A' B hA' hB).trans
    (add_le_add (hA'.tsum_le_tsum hControl hA) le_rfl)

end ScalarPlusNuclear.Proofs
