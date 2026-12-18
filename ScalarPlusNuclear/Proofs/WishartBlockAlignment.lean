import ScalarPlusNuclear.Proofs.HaarWishartComparison
import ScalarPlusNuclear.Proofs.OrthogonalFrameMarginal

noncomputable section

open Set InnerProductSpace
open scoped Matrix

namespace ScalarPlusNuclear.Proofs

private theorem orthogonalFrameAction_unitVec_apply {n : ℕ} (u : OrthogonalFrame n)
    (i j : Fin n) : orthogonalFrameAction u (unitVec ℝ j) i = u.val i j := by
  change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) u.val
    (WithLp.toLp 2 (Pi.single j 1)) i = _
  rw [Matrix.toEuclideanCLM_toLp, Matrix.mulVec_single_one]
  rfl

private theorem matrixPadLeft_mul_transpose_of_zero_tail {k r n : ℕ}
    (e : Fin k ⊕ Fin r ≃ Fin n) (D : Matrix (Fin n) (Fin k) ℝ)
    (hD : ∀ i j, D (e (.inr i)) j = 0) :
    D * Dᵀ = matrixPadLeft e ((D * Dᵀ).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) := by
  ext i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  simp only [matrixPadLeft, Matrix.coe_reindexRingEquiv, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply]
  cases i <;> cases j <;> simp [Matrix.mul_apply, hD]

/-- The Gram matrix of any rectangular array is conjugate to a square matrix
supported on a block of size the number of columns, even if the columns are
linearly dependent. -/
theorem exists_frameConjugate_matrixPadLeft_gram {k r n : ℕ}
    (e : Fin k ⊕ Fin r ≃ Fin n) (G : Matrix (Fin n) (Fin k) ℝ) :
    ∃ u : OrthogonalFrame n, ∃ A : Matrix (Fin k) (Fin k) ℝ,
      G * Gᵀ = frameConjugate u (matrixPadLeft e A) := by
  let c (j : Fin k) : Hilb ℝ n := WithLp.toLp 2 (fun i => G i j)
  let V := Submodule.span ℝ (range c)
  have hdim : Module.finrank ℝ V ≤ k := by
    change (range c).finrank ℝ ≤ k
    simpa only [Fintype.card_fin] using finrank_range_le_card (R := ℝ) c
  let b := stdOrthonormalBasis ℝ V
  let w (q : Fin (Module.finrank ℝ V)) : Hilb ℝ n := (b q).val
  have hw : Orthonormal ℝ w := by
    simpa [w, Function.comp_def] using b.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  let s : Fin (Module.finrank ℝ V) ↪ Fin n :=
    ((Fin.castLEEmb hdim).trans Function.Embedding.inl).trans e.toEmbedding
  obtain ⟨u,hu⟩ := exists_orthogonalFrameAction_eq s w hw
  have hu' (q : Fin (Module.finrank ℝ V)) (i : Fin n) : u.val i (s q) = w q i := by
    rw [← orthogonalFrameAction_unitVec_apply]
    exact congrArg (fun v : Fin (Module.finrank ℝ V) → Hilb ℝ n => v q i) hu
  let C (j : Fin k) : V := ⟨c j, Submodule.subset_span (mem_range_self j)⟩
  let a (j : Fin k) (q : Fin (Module.finrank ℝ V)) := b.repr (C j) q
  have hsum (i : Fin n) (j : Fin k) :
      ∑ q, a j q * u.val i (s q) = G i j := by
    simp_rw [hu']
    have h := congrArg (fun x : V => x.val i) (b.sum_repr (C j))
    simpa [a, w, C, c, smul_eq_mul] using h
  let D : Matrix (Fin n) (Fin k) ℝ :=
    Matrix.of (fun i j => ∑ q : Fin (Module.finrank ℝ V), if i = s q then a j q else 0)
  have hD (i : Fin r) (j : Fin k) : D (e (.inr i)) j = 0 := by
    change (∑ q : Fin (Module.finrank ℝ V), if e (.inr i) = s q then a j q else 0) = 0
    simp [s]
  have hGD : G = u.val * D := by
    ext i j
    rw [Matrix.mul_apply]
    change G i j = ∑ t, u.val i t * ∑ q, if t = s q then a j q else 0
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm (u.val i _)]
    exact (hsum i j).symm
  refine ⟨u, (D * Dᵀ).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl), ?_⟩
  rw [← matrixPadLeft_mul_transpose_of_zero_tail e D hD, hGD, Matrix.transpose_mul]
  change (u.val * D) * (Dᵀ * star u.val) = u.val * (D * Dᵀ) * star u.val
  simp only [Matrix.mul_assoc]

end ScalarPlusNuclear.Proofs
