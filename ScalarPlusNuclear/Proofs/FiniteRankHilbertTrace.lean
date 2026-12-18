import ScalarPlusNuclear.Consequences
import ScalarPlusNuclear.Proofs.HilbertTrace
import Mathlib.Analysis.InnerProductSpace.Trace

noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {𝕜 : Type} [RCLike 𝕜]
  {H G : Type} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  {ι κ : Type*}

private def diagonalTrace (b : HilbertBasis ι 𝕜 H) (S : H →L[𝕜] H) : 𝕜 :=
  ∑' i, ⟪b i, S (b i)⟫_𝕜

private theorem diagonalTrace_square_zero (b : HilbertBasis ι 𝕜 H) (c : HilbertBasis κ 𝕜 G)
    (A : G →L[𝕜] H) (B : H →L[𝕜] G)
    (hA : Summable fun j => ‖A (c j)‖ ^ 2) (hB : Summable fun i => ‖B (b i)‖ ^ 2)
    (hSq : ∀ x, A (B (A (B x))) = 0) : diagonalTrace b (A.comp B) = 0 := by
  let N := A.comp B
  let K := LinearMap.ker N.toLinearMap
  let : CompleteSpace K := N.isClosed_ker.completeSpace_coe
  have hleft (x : H) : K.starProjection (N x) = N x := K.starProjection_eq_self_iff.mpr (hSq x)
  have hright (x : H) : N (K.starProjection x) = 0 := K.starProjection_apply_mem x
  change diagonalTrace b N = 0
  have h := hilbertSchmidt_diagonal_trace_rotate b c A B K.starProjection hA hB
  change (∑' i, ⟪b i, K.starProjection (N (b i))⟫_𝕜) =
    ∑' i, ⟪b i, N (K.starProjection (b i))⟫_𝕜 at h
  simpa only [hleft, hright, inner_zero_right, tsum_zero, diagonalTrace] using h

private theorem diagonalTrace_on_invariant (b : HilbertBasis ι 𝕜 H) (c : HilbertBasis κ 𝕜 G)
    (A : G →L[𝕜] H) (B : H →L[𝕜] G)
    (hA : Summable fun j => ‖A (c j)‖ ^ 2) (hB : Summable fun i => ‖B (b i)‖ ^ 2)
    (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M]
    (L : M →L[𝕜] M) (hL : ∀ x : M, A (B (x : H)) = (L x : H))
    (hsq : ∀ x, A (B (A (B x))) ∈ M) :
    diagonalTrace b (A.comp B) = LinearMap.trace 𝕜 M L.toLinearMap := by
  let S := A.comp B
  let P := M.starProjection
  let R := ContinuousLinearMap.id 𝕜 H - P
  have hp (x : H) (hx : x ∈ M) : P x = x := M.starProjection_eq_self_iff.mpr hx
  have hr (x : H) (hx : x ∈ M) : R x = 0 := by simp [R, hp x hx]
  have hnil (x : H) : R (S (R (S x))) = 0 := by
    change R (S (S x - P (S x))) = 0
    rw [map_sub, map_sub, hr (S (S x)) (hsq x)]
    have hx : P (S x) ∈ M := M.starProjection_apply_mem (S x)
    have hSm : S (P (S x)) ∈ M := (hL ⟨P (S x), hx⟩).symm ▸ (L ⟨P (S x), hx⟩).property
    rw [hr _ hSm, sub_zero]
  have hz : diagonalTrace b (R.comp S) = 0 :=
    diagonalTrace_square_zero b c (R.comp A) B
      (hilbertSchmidt_summable_postcompose c A R hA) hB hnil
  have hPsum : Summable (fun i => ⟪b i, P (S (b i))⟫_𝕜) :=
    (hilbertSchmidt_diagonal_trace_cycle b c (P.comp A) B
    (hilbertSchmidt_summable_postcompose c A P hA) hB).1.of_norm
  have hRsum : Summable (fun i => ⟪b i, R (S (b i))⟫_𝕜) :=
    (hilbertSchmidt_diagonal_trace_cycle b c (R.comp A) B
    (hilbertSchmidt_summable_postcompose c A R hA) hB).1.of_norm
  have heq : diagonalTrace b S = diagonalTrace b (P.comp S) + diagonalTrace b (R.comp S) := by
    simp only [diagonalTrace, ContinuousLinearMap.comp_apply]
    rw [← hPsum.tsum_add hRsum]
    congr 1
    funext i
    change ⟪b i, S (b i)⟫_𝕜 = ⟪b i, P (S (b i))⟫_𝕜 + ⟪b i, R (S (b i))⟫_𝕜
    rw [← inner_add_right]
    congr 1
    change S (b i) = P (S (b i)) + (S (b i) - P (S (b i)))
    abel
  have hcyc : diagonalTrace b (P.comp S) = diagonalTrace b (S.comp P) :=
    hilbertSchmidt_diagonal_trace_rotate b c A B P hA hB
  rw [heq, hz, add_zero, hcyc]
  let d := stdOrthonormalBasis 𝕜 M
  let I : M →L[𝕜] H := M.subtypeL.comp L
  let Q := M.orthogonalProjectionOnto
  have hI : Summable fun j => ‖I (d.toHilbertBasis j)‖ ^ 2 := (hasSum_fintype _).summable
  have hQ : Summable fun i => ‖Q (b i)‖ ^ 2 := by
    simpa only [ContinuousLinearMap.adjoint_adjoint] using hilbertSchmidt_adjoint_summable
      d.toHilbertBasis b Q.adjoint (hasSum_fintype _).summable
  have hcycle := (hilbertSchmidt_diagonal_trace_cycle b d.toHilbertBasis I Q hI hQ).2.2
  have hSP (x : H) : S (P x) = I (Q x) := hL (Q x)
  have hQI (x : M) : Q (I x) = L x := M.orthogonalProjectionOnto_mem_subspace_eq_self (L x)
  unfold diagonalTrace
  simp only [ContinuousLinearMap.comp_apply, hSP, hcycle, hQI,
    OrthonormalBasis.coe_toHilbertBasis, tsum_fintype]
  exact (LinearMap.trace_eq_sum_inner L.toLinearMap d).symm

/-- A Hilbert trace computes the algebraic trace of a finite-rank product in the reverse order. -/
theorem finiteRankTrace_eq_hilbert_diagonal_of_comp {X : Type} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (b : HilbertBasis ι 𝕜 H) (c : HilbertBasis κ 𝕜 G)
    (P : H →L[𝕜] X) (Q : X →L[𝕜] H) (A : G →L[𝕜] H) (B : H →L[𝕜] G)
    (hA : Summable fun j => ‖A (c j)‖ ^ 2) (hB : Summable fun i => ‖B (b i)‖ ^ 2)
    (hPQ : IsFiniteRank (P.comp Q)) (hQP : Q.comp P = A.comp B) :
    FiniteRankTrace (P.comp Q) hPQ = ∑' i, ⟪b i, A (B (b i))⟫_𝕜 := by
  let F := LinearMap.range (P.comp Q).toLinearMap
  let : FiniteDimensional 𝕜 F := hPQ
  let J := Q.toLinearMap.comp F.subtype
  let M := LinearMap.range J
  let : FiniteDimensional 𝕜 M := inferInstanceAs (FiniteDimensional 𝕜 (LinearMap.range J))
  have hMF (x : M) : P (x : H) ∈ F := by
    obtain ⟨y, hy⟩ := x.property
    exact ⟨y, congrArg P hy⟩
  let p : M →ₗ[𝕜] F := (P.toLinearMap.comp M.subtype).codRestrict F hMF
  let q : F →ₗ[𝕜] M := J.rangeRestrict
  let L : M →L[𝕜] M := (q.comp p).toContinuousLinearMap
  have hL (x : M) : A (B (x : H)) = (L x : H) :=
    (DFunLike.congr_fun hQP (x : H)).symm
  have hs (x : H) : A (B (A (B x))) ∈ M := by
    have h (y : H) : A (B y) = Q (P y) := (DFunLike.congr_fun hQP y).symm
    rw [h, h]
    exact ⟨⟨P (Q (P x)), ⟨P x, rfl⟩⟩, rfl⟩
  have heq := diagonalTrace_on_invariant b c A B hA hB M L hL hs
  exact (LinearMap.trace_comp_comm' q p).trans heq.symm

end ScalarPlusNuclear.Proofs
