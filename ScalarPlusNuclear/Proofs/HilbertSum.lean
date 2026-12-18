import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {𝕜 E F ι κ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private def sumBasisFamily (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) :
    ι ⊕ κ → WithLp 2 (E × F) := Sum.elim (fun i => WithLp.toLp 2 (b i, 0))
      (fun j => WithLp.toLp 2 (0, c j))

private theorem sumBasisFamily_orthonormal (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) :
    Orthonormal 𝕜 (sumBasisFamily b c) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  cases i <;> cases j <;>
    simp [sumBasisFamily, orthonormal_iff_ite.mp b.orthonormal, orthonormal_iff_ite.mp c.orthonormal]

private theorem sumBasisFamily_total (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) :
    (Submodule.span 𝕜 (Set.range (sumBasisFamily b c)))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro z hz
  rw [Submodule.mem_bot]
  apply (WithLp.equiv 2 (E × F)).injective
  apply Prod.ext
  · change z.fst = 0
    apply b.repr.injective
    apply lp.ext
    funext i
    rw [b.repr_apply_apply]
    have h := (Submodule.mem_orthogonal _ _).mp hz _
      (Submodule.subset_span (Set.mem_range_self (Sum.inl i)))
    simpa [sumBasisFamily] using h
  · change z.snd = 0
    apply c.repr.injective
    apply lp.ext
    funext j
    rw [c.repr_apply_apply]
    have h := (Submodule.mem_orthogonal _ _).mp hz _
      (Submodule.subset_span (Set.mem_range_self (Sum.inr j)))
    simpa [sumBasisFamily] using h

variable [CompleteSpace E] [CompleteSpace F]

/-- The Hilbert basis of an ℓ²-product assembled from the bases of its two summands. -/
def hilbertBasisSum (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) :
    HilbertBasis (ι ⊕ κ) 𝕜 (WithLp 2 (E × F)) :=
  HilbertBasis.mkOfOrthogonalEqBot (sumBasisFamily_orthonormal b c) (sumBasisFamily_total b c)

private theorem hilbertBasisSum_apply (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F)
    (i : ι ⊕ κ) : hilbertBasisSum b c i = sumBasisFamily b c i :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (sumBasisFamily_orthonormal b c) (sumBasisFamily_total b c)) i

@[simp] theorem hilbertBasisSum_inl (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (i : ι) :
    hilbertBasisSum b c (Sum.inl i) = WithLp.toLp 2 (b i, 0) :=
  hilbertBasisSum_apply b c (Sum.inl i)

@[simp] theorem hilbertBasisSum_inr (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (j : κ) :
    hilbertBasisSum b c (Sum.inr j) = WithLp.toLp 2 (0, c j) :=
  hilbertBasisSum_apply b c (Sum.inr j)

end ScalarPlusNuclear.Proofs
