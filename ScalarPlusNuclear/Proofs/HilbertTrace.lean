import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {𝕜 E F ι κ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private theorem hasSum_sq_inner (b : HilbertBasis ι 𝕜 E) (x : E) :
    HasSum (fun i => ‖⟪b i, x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (b.repr x)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
    b.repr_apply_apply] using h

theorem hasSum_sq_apply_hilbertBasis [CompleteSpace E] (b : HilbertBasis ι 𝕜 E)
    (f : E →L[𝕜] 𝕜) : HasSum (fun i => ‖f (b i)‖ ^ 2) (‖f‖ ^ 2) := by
  let x := (InnerProductSpace.toDual 𝕜 E).symm f
  have hx : InnerProductSpace.toDual 𝕜 E x = f := (InnerProductSpace.toDual 𝕜 E).apply_symm_apply f
  have heval (y : E) : f y = ⟪x, y⟫_𝕜 := (DFunLike.congr_fun hx y).symm
  have hnorm : ‖x‖ = ‖f‖ := (InnerProductSpace.toDual 𝕜 E).symm.norm_map f
  simpa only [heval, norm_inner_symm (𝕜 := 𝕜) x, hnorm] using hasSum_sq_inner b x

private theorem hilbertMatrix_sq_summable (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F)
    (A : E →L[𝕜] F) (hA : Summable fun i => ‖A (b i)‖ ^ 2) :
    Summable (fun p : ι × κ => ‖⟪c p.2, A (b p.1)⟫_𝕜‖ ^ 2) := by
  apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).2
  exact ⟨fun i => (hasSum_sq_inner c (A (b i))).summable,
    by simpa only [fun i => (hasSum_sq_inner c (A (b i))).tsum_eq] using hA⟩

private def matrixProductEntries (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F)
    (A : F →L[𝕜] E) (B : E →L[𝕜] F) (p : ι × κ) : 𝕜 :=
  ⟪b p.1, A (c p.2)⟫_𝕜 * ⟪c p.2, B (b p.1)⟫_𝕜

private theorem summable_matrixProductEntries_norm (b : HilbertBasis ι 𝕜 E)
    (c : HilbertBasis κ 𝕜 F) (A : F →L[𝕜] E) (B : E →L[𝕜] F)
    (hA : Summable fun j => ‖A (c j)‖ ^ 2) (hB : Summable fun i => ‖B (b i)‖ ^ 2) :
    Summable (fun p : ι × κ => ‖matrixProductEntries b c A B p‖) := by
  have h := (hilbertMatrix_sq_summable c b A hA).prod_symm.add (hilbertMatrix_sq_summable b c B hB)
  apply h.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro p
  rw [matrixProductEntries, norm_mul]
  change ‖⟪b p.1, A (c p.2)⟫_𝕜‖ * ‖⟪c p.2, B (b p.1)⟫_𝕜‖ ≤
    ‖⟪b p.1, A (c p.2)⟫_𝕜‖ ^ 2 + ‖⟪c p.2, B (b p.1)⟫_𝕜‖ ^ 2
  nlinarith [sq_nonneg (‖⟪b p.1, A (c p.2)⟫_𝕜‖ - ‖⟪c p.2, B (b p.1)⟫_𝕜‖),
    sq_nonneg ‖⟪b p.1, A (c p.2)⟫_𝕜‖, sq_nonneg ‖⟪c p.2, B (b p.1)⟫_𝕜‖]

private theorem hasSum_matrixProductEntries_row (b : HilbertBasis ι 𝕜 E)
    (c : HilbertBasis κ 𝕜 F) (A : F →L[𝕜] E) (B : E →L[𝕜] F) (i : ι) :
    HasSum (fun j => matrixProductEntries b c A B (i, j)) ⟪b i, A (B (b i))⟫_𝕜 := by
  have h := ((innerSL 𝕜 (b i)).comp A).hasSum (c.hasSum_repr (B (b i)))
  simpa [matrixProductEntries, c.repr_apply_apply, innerSL_apply_apply, smul_eq_mul, mul_comm] using h

private theorem summable_diagonal_norm (b : HilbertBasis ι 𝕜 E)
    (c : HilbertBasis κ 𝕜 F) (A : F →L[𝕜] E) (B : E →L[𝕜] F)
    (hs : Summable (fun p : ι × κ => ‖matrixProductEntries b c A B p‖)) :
    Summable fun i => ‖⟪b i, A (B (b i))⟫_𝕜‖ := by
  have hrow (i : ι) := (hs.prod_factor i).hasSum
  apply (hs.hasSum.prod_fiberwise hrow).summable.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro i
  rw [← (hasSum_matrixProductEntries_row b c A B i).tsum_eq]
  exact norm_tsum_le_tsum_norm (hs.prod_factor i)

/-- For two square-summable Hilbert matrices, both product diagonals are absolutely
summable and have the same sum. The hypotheses use the Hilbert–Schmidt column sums. -/
theorem hilbertSchmidt_diagonal_trace_cycle (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F)
    (A : F →L[𝕜] E) (B : E →L[𝕜] F)
    (hA : Summable fun j => ‖A (c j)‖ ^ 2) (hB : Summable fun i => ‖B (b i)‖ ^ 2) :
    (Summable fun i => ‖⟪b i, A (B (b i))⟫_𝕜‖) ∧
    (Summable fun j => ‖⟪c j, B (A (c j))⟫_𝕜‖) ∧
    (∑' i, ⟪b i, A (B (b i))⟫_𝕜) = ∑' j, ⟪c j, B (A (c j))⟫_𝕜 := by
  have hs := summable_matrixProductEntries_norm b c A B hA hB
  have ht := summable_matrixProductEntries_norm c b B A hB hA
  refine ⟨summable_diagonal_norm b c A B hs, summable_diagonal_norm c b B A ht, ?_⟩
  have hab := (Summable.of_norm hs).hasSum.prod_fiberwise (hasSum_matrixProductEntries_row b c A B)
  have hba := (Summable.of_norm ht).hasSum.prod_fiberwise (hasSum_matrixProductEntries_row c b B A)
  rw [hab.tsum_eq, hba.tsum_eq]
  simpa [matrixProductEntries, Function.comp_def, mul_comm] using
    ((Equiv.prodComm ι κ).tsum_eq (matrixProductEntries c b B A))

/-- The product diagonal is bounded by the sum of the squared Hilbert–Schmidt norms. -/
theorem hilbertSchmidt_diagonal_trace_norm_le (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F)
    (A : F →L[𝕜] E) (B : E →L[𝕜] F)
    (hA : Summable fun j => ‖A (c j)‖ ^ 2) (hB : Summable fun i => ‖B (b i)‖ ^ 2) :
    ‖∑' i, ⟪b i, A (B (b i))⟫_𝕜‖ ≤ (∑' j, ‖A (c j)‖ ^ 2) + ∑' i, ‖B (b i)‖ ^ 2 := by
  let a (p : ι × κ) := ‖⟪b p.1, A (c p.2)⟫_𝕜‖ ^ 2
  let d (p : ι × κ) := ‖⟪c p.2, B (b p.1)⟫_𝕜‖ ^ 2
  have ha : Summable a := (hilbertMatrix_sq_summable c b A hA).prod_symm
  have hd : Summable d := hilbertMatrix_sq_summable b c B hB
  have haT : (∑' p, a p) = ∑' j, ‖A (c j)‖ ^ 2 := calc
    _ = ∑' p : κ × ι, ‖⟪b p.2, A (c p.1)⟫_𝕜‖ ^ 2 :=
      (Equiv.prodComm ι κ).tsum_eq (fun p => ‖⟪b p.2, A (c p.1)⟫_𝕜‖ ^ 2)
    _ = _ := ((hilbertMatrix_sq_summable c b A hA).hasSum.prod_fiberwise
      (fun j => hasSum_sq_inner b (A (c j)))).tsum_eq.symm
  have hdT : (∑' p, d p) = ∑' i, ‖B (b i)‖ ^ 2 :=
    (hd.hasSum.prod_fiberwise (fun i => hasSum_sq_inner c (B (b i)))).tsum_eq.symm
  have hmat := (summable_matrixProductEntries_norm b c A B hA hB).of_norm.hasSum
  rw [(hmat.prod_fiberwise (hasSum_matrixProductEntries_row b c A B)).tsum_eq, ← haT, ← hdT]
  apply hmat.norm_le_of_bounded (ha.hasSum.add hd.hasSum)
  intro p
  rw [matrixProductEntries, norm_mul]
  change ‖⟪b p.1, A (c p.2)⟫_𝕜‖ * ‖⟪c p.2, B (b p.1)⟫_𝕜‖ ≤
    ‖⟪b p.1, A (c p.2)⟫_𝕜‖ ^ 2 + ‖⟪c p.2, B (b p.1)⟫_𝕜‖ ^ 2
  nlinarith [sq_nonneg (‖⟪b p.1, A (c p.2)⟫_𝕜‖ - ‖⟪c p.2, B (b p.1)⟫_𝕜‖),
    sq_nonneg ‖⟪b p.1, A (c p.2)⟫_𝕜‖, sq_nonneg ‖⟪c p.2, B (b p.1)⟫_𝕜‖]

theorem hilbertSchmidt_adjoint_summable [CompleteSpace E] [CompleteSpace F]
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F)
    (A : E →L[𝕜] F) (hA : Summable fun i => ‖A (b i)‖ ^ 2) :
    Summable fun j => ‖A.adjoint (c j)‖ ^ 2 := by
  have ht := (hilbertMatrix_sq_summable b c A hA).prod_symm
  have hs : Summable (fun p : κ × ι => ‖⟪b p.2, A.adjoint (c p.1)⟫_𝕜‖ ^ 2) := by
    convert ht using 1
    ext p
    rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
    rfl
  have hsum := hs.hasSum.prod_fiberwise fun j => hasSum_sq_inner b (A.adjoint (c j))
  exact hsum.summable

theorem hilbertSchmidt_summable_of_basis [CompleteSpace E] [CompleteSpace F] {ι' : Type*}
    (b : HilbertBasis ι 𝕜 E) (b' : HilbertBasis ι' 𝕜 E) (c : HilbertBasis κ 𝕜 F)
    (A : E →L[𝕜] F) (hA : Summable fun i => ‖A (b i)‖ ^ 2) :
    Summable fun i => ‖A (b' i)‖ ^ 2 := by
  simpa only [ContinuousLinearMap.adjoint_adjoint] using
    hilbertSchmidt_adjoint_summable c b' A.adjoint (hilbertSchmidt_adjoint_summable b c A hA)

theorem hilbertSchmidt_diagonal_trace_basis_independent [CompleteSpace E] [CompleteSpace F]
    {ι' : Type*} (b : HilbertBasis ι 𝕜 E) (b' : HilbertBasis ι' 𝕜 E)
    (c : HilbertBasis κ 𝕜 F) (A : F →L[𝕜] E) (B : E →L[𝕜] F)
    (hA : Summable fun j => ‖A (c j)‖ ^ 2) (hB : Summable fun i => ‖B (b i)‖ ^ 2) :
    (∑' i, ⟪b i, A (B (b i))⟫_𝕜) = ∑' i, ⟪b' i, A (B (b' i))⟫_𝕜 :=
  (hilbertSchmidt_diagonal_trace_cycle b c A B hA hB).2.2.trans
    (hilbertSchmidt_diagonal_trace_cycle b' c A B hA
      (hilbertSchmidt_summable_of_basis b b' c B hB)).2.2.symm

section Composition

variable {G η : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

theorem hilbertSchmidt_summable_postcompose (b : HilbertBasis ι 𝕜 E)
    (A : E →L[𝕜] F) (C : F →L[𝕜] G) (hA : Summable fun i => ‖A (b i)‖ ^ 2) :
    Summable fun i => ‖C (A (b i))‖ ^ 2 := by
  apply (hA.mul_left (‖C‖ ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _)
  intro i
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (C.le_opNorm _)

theorem hilbertSchmidt_summable_precompose [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (d : HilbertBasis η 𝕜 G)
    (A : E →L[𝕜] F) (C : G →L[𝕜] E) (hA : Summable fun i => ‖A (b i)‖ ^ 2) :
    Summable fun i => ‖A (C (d i))‖ ^ 2 := by
  have h₁ := hilbertSchmidt_adjoint_summable b c A hA
  have h₂ : Summable fun j => ‖(C.adjoint.comp A.adjoint) (c j)‖ ^ 2 :=
    hilbertSchmidt_summable_postcompose c A.adjoint C.adjoint h₁
  simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_apply] using
    hilbertSchmidt_adjoint_summable c d (C.adjoint.comp A.adjoint) h₂

end Composition

theorem hilbertSchmidt_diagonal_trace_rotate [CompleteSpace E] [CompleteSpace F]
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F)
    (A : F →L[𝕜] E) (B : E →L[𝕜] F) (C : E →L[𝕜] E)
    (hA : Summable fun j => ‖A (c j)‖ ^ 2) (hB : Summable fun i => ‖B (b i)‖ ^ 2) :
    (∑' i, ⟪b i, C (A (B (b i)))⟫_𝕜) = ∑' i, ⟪b i, A (B (C (b i)))⟫_𝕜 := by
  have h₁ := hilbertSchmidt_diagonal_trace_cycle b c (C.comp A) B
    (hilbertSchmidt_summable_postcompose c A C hA) hB
  have h₂ := hilbertSchmidt_diagonal_trace_cycle b c A (B.comp C) hA
    (hilbertSchmidt_summable_precompose b c b B C hB)
  exact h₁.2.2.trans h₂.2.2.symm

end ScalarPlusNuclear.Proofs
