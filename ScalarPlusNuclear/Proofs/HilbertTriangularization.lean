import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

noncomputable section

open scoped InnerProductSpace
open Module End

namespace ScalarPlusNuclear.Proofs

/-- A linear endomorphism of a finite-dimensional complex inner product space is upper
triangular in an orthonormal basis. -/
theorem exists_schur_orthonormalBasis (n : ℕ) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (hn : finrank ℂ E = n) (T : End ℂ E) :
    ∃ b : OrthonormalBasis (Fin n) ℂ E, ∀ i j, j < i → ⟪b i, T (b j)⟫_ℂ = 0 := by
  classical
  induction n generalizing E with
  | zero =>
    exact ⟨(stdOrthonormalBasis ℂ E).reindex (finCongr hn), fun i => Fin.elim0 i⟩
  | succ n ih =>
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℂ E)
    obtain ⟨z, hz⟩ := T.exists_eigenvalue
    obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
    have hx0 : x ≠ 0 := hx.2
    have hTx : T x = z • x := mem_eigenspace_iff.mp hx.1
    let L : Submodule ℂ E := ℂ ∙ x
    let W := Lᗮ
    have hLdim : finrank ℂ L = 1 := finrank_span_singleton hx0
    have hWdim : finrank ℂ W = n := by
      have hDim := Submodule.finrank_add_eq_of_isCompl L.isCompl_orthogonal
      change finrank ℂ L + finrank ℂ W = finrank ℂ E at hDim
      omega
    have hLinv (u : L) : T (u : E) ∈ L := by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp u.property
      rw [← ha, map_smul, hTx]
      exact L.smul_mem _ (L.smul_mem _ (Submodule.mem_span_singleton_self x))
    let Q : End ℂ W := W.orthogonalProjectionOnto.toLinearMap.comp (T.comp W.subtype)
    obtain ⟨bW, hbW⟩ := ih hWdim Q
    let bL := (stdOrthonormalBasis ℂ L).reindex (finCongr hLdim)
    let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n)))
    let b := ((bL.prod bW).map L.orthogonalDecomposition.symm).reindex e
    have hbL (i : Fin 1) : b (e (Sum.inl i)) = (bL i : E) := by
      simp [b, OrthonormalBasis.prod_apply]
      change (bL i : E) + 0 = (bL i : E)
      exact add_zero _
    have hbR (i : Fin n) : b (e (Sum.inr i)) = (bW i : E) := by
      simp [b, OrthonormalBasis.prod_apply]
      change 0 + (bW i : E) = (bW i : E)
      exact zero_add _
    have heL (i : Fin 1) : e (Sum.inl i) = 0 := by
      apply Fin.ext
      simp [e, finSumFinEquiv_apply_left, Fin.eq_zero i]
    have heR (i : Fin n) : e (Sum.inr i) = i.succ := by
      apply Fin.ext
      simp [e, finSumFinEquiv_apply_right]
    refine ⟨b, ?_⟩
    intro i j hji
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    cases i with
    | inl i => rw [heL] at hji; exact (Fin.not_lt_zero _ hji).elim
    | inr i =>
      cases j with
      | inl j =>
        rw [hbL, hbR]
        exact (Submodule.mem_orthogonal' _ _).1 (bW i).property _ (hLinv (bL j))
      | inr j =>
        rw [hbR, hbR, ← W.inner_orthogonalProjectionOnto_eq_of_mem_left]
        apply hbW i j
        rwa [heR, heR, Fin.succ_lt_succ_iff] at hji

end ScalarPlusNuclear.Proofs
