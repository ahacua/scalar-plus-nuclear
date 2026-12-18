import ScalarPlusNuclear.Proofs.FiniteSpectralSchur
import ScalarPlusNuclear.Proofs.HilbertFlagTransport
import ScalarPlusNuclear.Proofs.HilbertSpectralDiagonals

noncomputable section

open scoped InnerProductSpace
open Module End

namespace ScalarPlusNuclear.Proofs

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem finrank_image_under_injective_on (T : Operators ℂ H) (V : Submodule ℂ H)
    (h : Set.InjOn T V) : finrank ℂ (V.map T.toLinearMap) = finrank ℂ V := by
  let L : V →ₗ[ℂ] V.map T.toLinearMap := (T.toLinearMap.comp V.subtype).codRestrict _
    (fun x => Submodule.mem_map_of_mem x.property)
  have hL : Function.Bijective L := by
    constructor
    · intro x y hxy
      exact Subtype.ext (h x.property y.property (congrArg Subtype.val hxy))
    · intro y
      obtain ⟨x, hx, hxy⟩ := y.property
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  exact (LinearEquiv.ofBijective L hL).finrank_eq.symm

private theorem finiteSchur_flag_transport {T : Operators ℂ H} {s : Finset ℂ}
    (d : FiniteSpectralSchurBasis T s) (hV : FiniteDimensional ℂ (finiteSpectralSubspace T s))
    (hs : ∀ z ∈ s, z ≠ 0) (i : Fin d.n) :
    flagSpan (fun j => T (d.basis j : H)) (Set.Iio i) = flagSpan (fun j => (d.basis j : H)) (Set.Iio i) := by
  let V := finiteSpectralSubspace T s
  let u (j : Fin d.n) : H := d.basis j
  let P := flagSpan u (Set.Iio i)
  have hP : P ≤ V := Submodule.span_le.mpr (by rintro _ ⟨j, _, rfl⟩; exact (d.basis j).property)
  have : FiniteDimensional ℂ P := FiniteDimensional.of_injective (Submodule.inclusion hP)
    (Submodule.inclusion_injective hP)
  have hinv : P.map T.toLinearMap ≤ P := by
    rw [flagSpan_map]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    let y : V := ⟨T (u j), finiteSpectralSubspace_invariant T s _ (d.basis j).property⟩
    have hrepr : T (u j) = ∑ k : Fin d.n, ⟪u k, T (u j)⟫_ℂ • u k := by
      have h := congrArg (fun x : V => (x : H)) (d.basis.sum_repr y)
      simp only [Submodule.coe_sum, Submodule.coe_smul, OrthonormalBasis.repr_apply_apply] at h
      change (∑ k : Fin d.n, ⟪u k, T (u j)⟫_ℂ • u k) = T (u j) at h
      exact h.symm
    change T (u j) ∈ P
    rw [hrepr]
    apply P.sum_mem
    intro k _
    by_cases hk : k < i
    · exact P.smul_mem _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    · have hkj : j < k := (show j < i from hj).trans_le (le_of_not_gt hk)
      rw [show ⟪u k, T (u j)⟫_ℂ = 0 from d.upper k j hkj, zero_smul]
      exact P.zero_mem
  have hEq : P.map T.toLinearMap = P := Submodule.eq_of_le_of_finrank_eq hinv
    (finrank_image_under_injective_on T P ((finiteSpectralSubspace_injective T s hs).mono hP))
  exact (flagSpan_map u (Set.Iio i) T).symm.trans hEq

theorem hilbertProductDiagonalExistence : HilbertProductDiagonalExistence := by
  classical
  intro H _ _ _ ι b R hne hR s
  let T := R.prod
  have hT : IsCompactOperator T := hilbertProduct_isCompact b R hne hR
  let e : NonzeroComplex ↪ ℂ := ⟨Subtype.val, Subtype.val_injective⟩
  let S : Finset ℂ := s.map e
  have hS (z : ℂ) (hz : z ∈ S) : z ≠ 0 := by
    obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hz
    exact v.property
  obtain ⟨d⟩ := finiteSpectralSchurBasis_exists hT S hS
  let V := finiteSpectralSubspace T S
  have hV : FiniteDimensional ℂ V := finiteSpectralSubspace_finiteDimensional hT S hS
  let u (i : Fin d.n) : H := d.basis i
  have hu : Orthonormal ℂ u := d.basis.orthonormal
  have hlin : LinearIndependent ℂ (fun i => T (u i)) := by
    let F := T.toLinearMap.comp V.subtype
    have hF : Function.Injective F := fun x y hxy =>
      Subtype.ext (finiteSpectralSubspace_injective T S hS x.property y.property hxy)
    exact d.basis.toBasis.linearIndependent.map' F (LinearMap.ker_eq_bot.mpr hF)
  obtain ⟨p, q, hp, hq, he⟩ := hilbertFlagTransport hu hu R hne hlin
    (finiteSchur_flag_transport d hV hS)
  let label (i : Fin d.n) : NonzeroComplex := ⟨⟪u i, T (u i)⟫_ℂ, hS _ (d.diagonal_mem i)⟩
  have hLabel (i : Fin d.n) : label i ∈ s := by
    obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp (d.diagonal_mem i)
    exact (Subtype.ext heq : v = label i) ▸ hv
  refine ⟨{
    n := d.n
    label := label
    label_mem := hLabel
    input := p
    output := q
    orthonormal_input := hp
    unit_output := fun j => (hq j).1
    label_eq := he
    multiplicity := ?_ }⟩
  intro z hz
  simpa only [Subtype.ext_iff, label] using d.diagonal_multiplicity (z : ℂ) (Finset.mem_map_of_mem e hz)

theorem lemma92 : ScalarPlusNuclear.Lemma92 :=
  lemma92_of_hilbertProductDiagonalExistence hilbertProductDiagonalExistence

end ScalarPlusNuclear.Proofs
