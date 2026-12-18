import ScalarPlusNuclear.Proofs.CompactGeneralizedEigenspaces
import ScalarPlusNuclear.Proofs.HilbertTriangularization
import Mathlib.LinearAlgebra.Eigenspace.Zero

noncomputable section

open scoped InnerProductSpace
open Module End

namespace ScalarPlusNuclear.Proofs

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The span of the maximal generalized eigenspaces belonging to a finite set. -/
def finiteSpectralSubspace (T : Operators ℂ H) (s : Finset ℂ) : Submodule ℂ H :=
  ⨆ z : s, maxGenEigenspace T.toLinearMap z.val

theorem finiteSpectralSubspace_finiteDimensional {T : Operators ℂ H} (hT : IsCompactOperator T)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ≠ 0) : FiniteDimensional ℂ (finiteSpectralSubspace T s) := by
  let : ∀ z : s, FiniteDimensional ℂ (maxGenEigenspace T.toLinearMap z.val) := fun z =>
    finiteDimensional_maxGenEigenspace_of_compact hT (hs z.val z.property)
  unfold finiteSpectralSubspace
  infer_instance

theorem finiteSpectralSubspace_invariant (T : Operators ℂ H) (s : Finset ℂ) :
    ∀ x ∈ finiteSpectralSubspace T s, T x ∈ finiteSpectralSubspace T s := by
  have hle : (finiteSpectralSubspace T s).map T.toLinearMap ≤ finiteSpectralSubspace T s := by
    unfold finiteSpectralSubspace
    rw [Submodule.map_iSup]
    apply iSup_le
    intro z
    exact (map_genEigenspace_le T.toLinearMap rfl z.val ⊤).trans
      (le_iSup (fun w : s => maxGenEigenspace T.toLinearMap w.val) z)
  intro x hx
  exact hle (Submodule.mem_map_of_mem hx)

theorem finiteSpectralSubspace_disjoint_of_not_mem (T : Operators ℂ H) (s : Finset ℂ) {z : ℂ}
    (hz : z ∉ s) : Disjoint (maxGenEigenspace T.toLinearMap z) (finiteSpectralSubspace T s) := by
  have h := (independent_maxGenEigenspace T.toLinearMap).disjoint_biSup (y := (s : Set ℂ)) hz
  refine h.mono_right (iSup_le fun w : s => ?_)
  exact le_iSup_of_le w.val (le_iSup (fun _ : w.val ∈ (s : Set ℂ) => maxGenEigenspace T.toLinearMap w.val)
    w.property)

theorem finiteSpectralSubspace_injective (T : Operators ℂ H) (s : Finset ℂ) (hs : ∀ z ∈ s, z ≠ 0) :
    Set.InjOn T (finiteSpectralSubspace T s) := by
  intro x hx y hy hxy
  have h0 : x - y ∈ maxGenEigenspace T.toLinearMap 0 := by
    rw [mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    simpa only [zero_smul, sub_zero, pow_one, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero] using hxy
  exact sub_eq_zero.mp ((Submodule.disjoint_def.mp
    (finiteSpectralSubspace_disjoint_of_not_mem T s (fun hz => hs 0 hz rfl)))
    (x - y) h0 ((finiteSpectralSubspace T s).sub_mem hx hy))

private theorem finrank_maxGen_restrict_mem (T : Operators ℂ H) (s : Finset ℂ) {z : ℂ} (hz : z ∈ s) :
    finrank ℂ (maxGenEigenspace (LinearMap.restrict T.toLinearMap (finiteSpectralSubspace_invariant T s)) z) =
      finrank ℂ (maxGenEigenspace T.toLinearMap z) := by
  unfold maxGenEigenspace
  rw [genEigenspace_restrict]
  exact (Submodule.comapSubtypeEquivOfLe
    (p := maxGenEigenspace T.toLinearMap z)
    (q := finiteSpectralSubspace T s) (le_iSup (fun u : s => maxGenEigenspace T.toLinearMap u.val) ⟨z, hz⟩)).finrank_eq

private theorem maxGen_restrict_eq_bot_not_mem (T : Operators ℂ H) (s : Finset ℂ) {z : ℂ} (hz : z ∉ s) :
    maxGenEigenspace (LinearMap.restrict T.toLinearMap (finiteSpectralSubspace_invariant T s)) z = ⊥ := by
  unfold maxGenEigenspace
  rw [genEigenspace_restrict]
  apply (Submodule.eq_bot_iff _).2
  intro x hx
  apply Subtype.ext
  exact (Submodule.disjoint_def.mp (finiteSpectralSubspace_disjoint_of_not_mem T s hz)) (x : H) hx x.property

private theorem schur_diagonal_multiplicity {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (n : ℕ) (b : OrthonormalBasis (Fin n) ℂ E) (U : End ℂ E)
    (hTri : ∀ i j, j < i → ⟪b i, U (b j)⟫_ℂ = 0) (z : ℂ) :
    (Finset.univ.filter fun i => ⟪b i, U (b i)⟫_ℂ = z).card =
      finrank ℂ (maxGenEigenspace U z) := by
  classical
  let a (i : Fin n) : ℂ := ⟪b i, U (b i)⟫_ℂ
  let M := U.toMatrix b.toBasis b.toBasis
  have hM (i j : Fin n) : M i j = ⟪b i, U (b j)⟫_ℂ := by
    simpa only [M, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply]
      using b.repr_apply_apply (U (b j)) i
  have hUpper : M.IsUpperTriangular := fun i j hij => (hM i j).trans (hTri i j hij)
  have hp : U.charpoly = ∏ i, (Polynomial.X - Polynomial.C (a i)) := by
    rw [← U.charpoly_toMatrix b.toBasis, Matrix.charpoly_of_isUpperTriangular M hUpper]
    simp only [a, hM]
  have hroot : U.charpoly.roots = (Finset.univ.val.map a) := by
    rw [hp]
    simpa only [Finset.prod, Multiset.map_map, Function.comp_def] using
      Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map a)
  rw [U.finrank_maxGenEigenspace_eq, ← Polynomial.count_roots, hroot, Multiset.count_map]
  simp only [← Finset.filter_val, a, eq_comm (a := z)]
  rfl

/-- Finite spectral data of the Schur basis on the invariant spectral subspace. -/
structure FiniteSpectralSchurBasis (T : Operators ℂ H) (s : Finset ℂ) where
  n : ℕ
  basis : OrthonormalBasis (Fin n) ℂ (finiteSpectralSubspace T s)
  upper : ∀ i j, j < i → ⟪(basis i : H), T (basis j : H)⟫_ℂ = 0
  diagonal_mem : ∀ i, ⟪(basis i : H), T (basis i : H)⟫_ℂ ∈ s
  diagonal_multiplicity : ∀ z ∈ s, (Finset.univ.filter fun i => ⟪(basis i : H), T (basis i : H)⟫_ℂ = z).card =
    finrank ℂ (maxGenEigenspace T.toLinearMap z)

theorem finiteSpectralSchurBasis_exists {T : Operators ℂ H} (hT : IsCompactOperator T)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ≠ 0) : Nonempty (FiniteSpectralSchurBasis T s) := by
  classical
  let V := finiteSpectralSubspace T s
  let : FiniteDimensional ℂ V := finiteSpectralSubspace_finiteDimensional hT s hs
  let U := LinearMap.restrict T.toLinearMap (finiteSpectralSubspace_invariant T s)
  obtain ⟨b, hb⟩ := exists_schur_orthonormalBasis (finrank ℂ V) rfl U
  refine ⟨{ n := finrank ℂ V, basis := b, upper := hb, diagonal_mem := ?_, diagonal_multiplicity := ?_ }⟩
  · intro i
    by_contra hi
    let z := ⟪(b i : H), T (b i : H)⟫_ℂ
    have hz : maxGenEigenspace U z = ⊥ := maxGen_restrict_eq_bot_not_mem T s hi
    have hc := schur_diagonal_multiplicity _ b U hb z
    rw [hz, finrank_bot] at hc
    have hm : i ∈ Finset.univ.filter fun j => ⟪b j, U (b j)⟫_ℂ = z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact (Finset.card_pos.mpr ⟨i, hm⟩).ne' hc
  · intro z hz
    exact (schur_diagonal_multiplicity _ b U hb z).trans (finrank_maxGen_restrict_mem T s hz)

end ScalarPlusNuclear.Proofs
