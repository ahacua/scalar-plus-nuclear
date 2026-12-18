import ScalarPlusNuclear.Proofs.ProjectionEstimates
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section

open Filter Topology Set

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private def partialSums (e : ℕ → X) (a : ℕ → 𝕜) (n : ℕ) : X :=
  ∑ i ∈ Finset.range n, a i • e i

private def supportCoefficients (s : Finset ℕ) (a : ℕ → 𝕜) (i : ℕ) : 𝕜 :=
  if i ∈ s then a i else 0

private theorem partialSums_support (e : ℕ → X) (a : ℕ → 𝕜) {s : Finset ℕ} {n : ℕ}
    (hs : s ⊆ Finset.range n) :
    partialSums e (supportCoefficients s a) n = ∑ i ∈ s, a i • e i := by
  simp only [partialSums, supportCoefficients, ite_smul, zero_smul, ← Finset.sum_filter]
  congr 1
  ext i
  exact Finset.mem_filter.trans ⟨And.right, fun hi => ⟨hs hi, hi⟩⟩

private theorem tendsto_partialSums_support (e : ℕ → X) (a : ℕ → 𝕜) (s : Finset ℕ) :
    Tendsto (partialSums e (supportCoefficients s a)) atTop (𝓝 (∑ i ∈ s, a i • e i)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (s.sup id + 1)] with n hn
  symm
  apply partialSums_support
  intro i hi
  exact Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hi) (by omega))

private theorem basis_independent (e : ℕ → X)
    (he : ∀ x : X, ∃! a : ℕ → 𝕜, Tendsto (partialSums e a) atTop (𝓝 x)) :
    LinearIndependent 𝕜 e := by
  rw [linearIndependent_iff']
  intro s a hsum i hi
  have ha := tendsto_partialSums_support e a s
  rw [hsum] at ha
  have hzero : Tendsto (partialSums e (fun _ => (0 : 𝕜))) atTop (𝓝 (0 : X)) := by
    apply tendsto_const_nhds.congr
    intro n
    simp only [partialSums, zero_smul, Finset.sum_const_zero]
  have h := (he 0).unique ha hzero
  simpa [supportCoefficients, hi] using congrFun h i

private abbrev Seq (X : Type) [TopologicalSpace X] := C(OnePoint ℕ, X)

private def valueAt (t : OnePoint ℕ) : Seq X →L[𝕜] X := ContinuousMap.evalCLM 𝕜 t

private def stepAt (n : ℕ) : Seq X →L[𝕜] X := valueAt (↑(n + 1) : OnePoint ℕ) - valueAt (↑n)

private def partialSumSpace (e : ℕ → X) : Submodule 𝕜 (Seq X) :=
  (valueAt (↑(0 : ℕ) : OnePoint ℕ)).ker ⊓ ⨅ n,
    (Submodule.span 𝕜 ({e n} : Set X)).comap (stepAt n).toLinearMap

private theorem isClosed_partialSumSpace (e : ℕ → X) :
    IsClosed (partialSumSpace (𝕜 := 𝕜) e : Set (Seq X)) := by
  unfold partialSumSpace
  rw [Submodule.coe_inf, Submodule.coe_iInf]
  apply (valueAt (𝕜 := 𝕜) (↑(0 : ℕ) : OnePoint ℕ)).isClosed_ker.inter
  apply isClosed_iInter
  intro n
  have h : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({e n} : Set X)) :=
    FiniteDimensional.span_of_finite 𝕜 (finite_singleton _)
  exact (Submodule.span 𝕜 ({e n} : Set X)).closed_of_finiteDimensional.preimage (stepAt n).continuous

private theorem partialSumSpace_repr (e : ℕ → X) (f : partialSumSpace (𝕜 := 𝕜) e) :
    ∃ a : ℕ → 𝕜, ∀ n, partialSums e a n = (f : Seq X) (↑n) := by
  have h0 : (f : Seq X) (↑(0 : ℕ)) = 0 := f.property.1
  have hs (n : ℕ) : (f : Seq X) (↑(n + 1)) - (f : Seq X) (↑n) ∈ Submodule.span 𝕜 {e n} :=
    ((Submodule.mem_iInf _).mp f.property.2) n
  choose a ha using fun n => Submodule.mem_span_singleton.mp (hs n)
  refine ⟨a, fun n => ?_⟩
  induction n with
  | zero => simpa [partialSums] using h0.symm
  | succ n ih =>
    simp only [partialSums, Finset.sum_range_succ] at ih ⊢
    rw [ih, ha n]
    abel

private def mkPartialSumSeq (e : ℕ → X) (a : ℕ → 𝕜) (x : X)
    (hx : Tendsto (partialSums e a) atTop (𝓝 x)) : partialSumSpace (𝕜 := 𝕜) e := by
  let f := OnePoint.continuousMapMkNat (partialSums e a) x hx
  refine ⟨f, ⟨?_, (Submodule.mem_iInf _).mpr fun n => ?_⟩⟩
  · change partialSums e a 0 = 0
    simp [partialSums]
  · change partialSums e a (n + 1) - partialSums e a n ∈ Submodule.span 𝕜 {e n}
    simpa [partialSums, Finset.sum_range_succ] using
      (Submodule.smul_mem (Submodule.span 𝕜 {e n}) (a n) (Submodule.subset_span (mem_singleton _)))

private def limitEquiv [CompleteSpace X] (e : ℕ → X)
    (he : ∀ x : X, ∃! a : ℕ → 𝕜, Tendsto (partialSums e a) atTop (𝓝 x)) :
    partialSumSpace (𝕜 := 𝕜) e ≃L[𝕜] X := by
  let S := partialSumSpace (𝕜 := 𝕜) e
  have : CompleteSpace S := (isClosed_partialSumSpace (𝕜 := 𝕜) e).completeSpace_coe
  let L : S →L[𝕜] X := (valueAt OnePoint.infty).comp S.subtypeL
  apply ContinuousLinearEquiv.ofBijective L
  · apply LinearMap.ker_eq_bot.mpr
    intro f g heq
    obtain ⟨a, ha⟩ := partialSumSpace_repr e f
    obtain ⟨b, hb⟩ := partialSumSpace_repr e g
    have hlimf := (OnePoint.continuous_iff_from_nat (f : Seq X)).1 (f : Seq X).continuous
    have hlimg := (OnePoint.continuous_iff_from_nat (g : Seq X)).1 (g : Seq X).continuous
    change (f : Seq X) OnePoint.infty = (g : Seq X) OnePoint.infty at heq
    have hfg := (he ((g : Seq X) OnePoint.infty)).unique
      (heq ▸ hlimf.congr fun n => (ha n).symm) (hlimg.congr fun n => (hb n).symm)
    apply Subtype.ext
    ext t
    refine OnePoint.rec heq (fun n => ?_) t
    rw [← ha n, ← hb n, hfg]
  · apply LinearMap.range_eq_top.mpr
    intro x
    obtain ⟨a, ha, -⟩ := he x
    exact ⟨mkPartialSumSeq e a x ha, rfl⟩

private theorem noSchauderBasis' {𝕜 : Type} [RCLike 𝕜] : ScalarPlusNuclear.NoSchauderBasis 𝕜 := by
  intro X _ _ _ hX hB
  obtain ⟨e, he⟩ := hB
  have hind := basis_independent e he
  obtain ⟨a, ha, hprojection⟩ := projectionEstimates (𝕜 := 𝕜) X hX
  let L := limitEquiv e he
  let P (n : ℕ) : Operators 𝕜 X :=
    ((valueAt (↑n : OnePoint ℕ)).comp (partialSumSpace e).subtypeL).comp L.symm.toContinuousLinearMap
  have hP_apply (n : ℕ) (x : X) : P n x = (L.symm x : Seq X) (↑n) := rfl
  have hnorm (n : ℕ) : ‖P n‖ ≤ ‖L.symm.toContinuousLinearMap‖ := by
    apply ContinuousLinearMap.opNorm_le_bound (P n) (norm_nonneg (L.symm.toContinuousLinearMap))
    intro x
    rw [hP_apply]
    exact (ContinuousMap.norm_coe_le_norm _ _).trans
      (L.symm.toContinuousLinearMap.le_opNorm x)
  have hP_sum (n : ℕ) (x : X) (b : ℕ → 𝕜) (hb : Tendsto (partialSums e b) atTop (𝓝 x)) :
      P n x = partialSums e b n := by
    have hL' : L (mkPartialSumSeq e b x hb) = x := rfl
    rw [hP_apply, ← hL', L.symm_apply_apply]
    rfl
  have hrank (n : ℕ) : LinearMap.range (P n).toLinearMap =
      Submodule.span 𝕜 (range fun i : Fin n => e i) := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      obtain ⟨b, hb⟩ := partialSumSpace_repr e (L.symm x)
      rw [show (P n).toLinearMap x = partialSums e b n from (hP_apply n x).trans (hb n).symm]
      apply Submodule.sum_mem
      intro i hi
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩)
    · apply Submodule.span_le.mpr
      rintro y ⟨i, rfl⟩
      let b : ℕ → 𝕜 := supportCoefficients {i.val} (fun _ => 1)
      have hb : Tendsto (partialSums e b) atTop (𝓝 (e i)) := by
        simpa only [Finset.sum_singleton, one_smul] using
          tendsto_partialSums_support e (fun _ => (1 : 𝕜)) {i.val}
      refine ⟨e i, ?_⟩
      change P n (e i) = e i
      rw [hP_sum n _ b hb]
      simp only [b, partialSums_support e _ (Finset.singleton_subset_iff.mpr
        (Finset.mem_range.mpr i.isLt)), Finset.sum_singleton, one_smul]
  obtain ⟨n, hn⟩ := exists_nat_gt (a * ‖L.symm.toContinuousLinearMap‖ ^ 2)
  have hidem : P n * P n = P n := by
    ext x
    change P n (P n x) = P n x
    obtain ⟨b, hb⟩ := partialSumSpace_repr e (L.symm x)
    have hsum : P n x = partialSums e b n := (hP_apply n x).trans (hb n).symm
    have ht := tendsto_partialSums_support e b (Finset.range n)
    rw [← show P n x = ∑ i ∈ Finset.range n, b i • e i from hsum] at ht
    rw [hP_sum n _ _ ht, partialSums_support e b (Finset.Subset.refl _)]
    exact hsum.symm
  have hfinite : IsFiniteRank (P n) := by
    unfold IsFiniteRank
    rw [hrank]
    exact FiniteDimensional.span_of_finite 𝕜 (finite_range _)
  have heq : Module.finrank 𝕜 (LinearMap.range (P n).toLinearMap) = n := by
    rw [hrank]
    change Module.finrank 𝕜 (Submodule.span 𝕜 (range (e ∘ (Fin.val : Fin n → ℕ)))) = n
    rw [finrank_span_eq_card (hind.comp Fin.val Fin.val_injective), Fintype.card_fin]
  have hbound := (hprojection (P n) hidem).2 hfinite
  rw [heq] at hbound
  apply (not_lt_of_ge (hbound.trans ?_)) hn
  gcongr
  exact hnorm n

theorem noSchauderBasisReal : ScalarPlusNuclear.NoSchauderBasis ℝ := noSchauderBasis'

theorem noSchauderBasisComplex : ScalarPlusNuclear.NoSchauderBasis ℂ := noSchauderBasis'

end ScalarPlusNuclear.Proofs
