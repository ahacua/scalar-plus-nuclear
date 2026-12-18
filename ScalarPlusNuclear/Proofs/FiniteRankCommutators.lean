import ScalarPlusNuclear.Proofs.CompactIdeal

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Taking the trace on a finite-dimensional subspace containing the range gives the same value. -/
theorem finiteRankTrace_on_superspace {T : Operators 𝕜 X} (hT : IsFiniteRank T)
    (W : Submodule 𝕜 X) [FiniteDimensional 𝕜 W] (hW : LinearMap.range T.toLinearMap ≤ W) :
    FiniteRankTrace T hT = LinearMap.trace 𝕜 W
      ((Submodule.inclusion hW).comp (T.toLinearMap.rangeRestrict.comp W.subtype)) := by
  let : FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap) := hT
  exact LinearMap.trace_comp_comm' (Submodule.inclusion hW) (T.toLinearMap.rangeRestrict.comp W.subtype)

theorem finiteRankTrace_sum_smulRight {T : Operators 𝕜 X} (hT : IsFiniteRank T) {n : ℕ}
    (f : Fin n → Dual 𝕜 X) (y : Fin n → X) (h : T = ∑ i, (f i).smulRight (y i)) :
    FiniteRankTrace T hT = ∑ i, f i (y i) := by
  let W := Submodule.span 𝕜 (Set.range y)
  let : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range y)
  have hW : LinearMap.range T.toLinearMap ≤ W := by
    rintro _ ⟨x, rfl⟩
    change T x ∈ W
    rw [h, sum_apply]
    exact W.sum_mem fun i _ => W.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  let v i : W := ⟨y i, Submodule.subset_span (Set.mem_range_self i)⟩
  let φ i : W →ₗ[𝕜] 𝕜 := (f i).toLinearMap.comp W.subtype
  have hexpand : (Submodule.inclusion hW).comp (T.toLinearMap.rangeRestrict.comp W.subtype) =
      ∑ i, (φ i).smulRight (v i) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change T x = ((∑ i, (φ i).smulRight (v i)) x : W)
    simp only [h, sum_apply, LinearMap.sum_apply, Submodule.coe_sum,
      LinearMap.smulRight_apply, Submodule.coe_smul]
    rfl
  rw [finiteRankTrace_on_superspace hT W hW, hexpand, map_sum]
  simp [φ, v]

private theorem rankOne_commutator (f g : Dual 𝕜 X) (y u : X) (hg : g u = 1) :
    g.smulRight y * f.smulRight u - f.smulRight u * g.smulRight y =
      f.smulRight y - f y • g.smulRight u := by
  ext x
  change g (f x • u) • y - f (g x • y) • u = f x • y - f y • g x • u
  simp only [map_smul, hg, smul_eq_mul, mul_one, smul_smul, mul_comm (g x)]

theorem finiteRank_sumOfCommutators_of_trace_zero {T : Operators 𝕜 X} (hT : IsFiniteRank T)
    (ht : FiniteRankTrace T hT = 0) : IsSumOfCommutators T := by
  by_cases hz : T = 0
  · subst T
    exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  have hex : ∃ x, T x ≠ 0 := by
    by_contra! hx
    exact hz (ContinuousLinearMap.ext hx)
  obtain ⟨x, hx⟩ := hex
  obtain ⟨g, hg⟩ := exists_apply_eq_one (𝕜 := 𝕜) hx
  obtain ⟨n, f, y, heq⟩ := isFiniteRank_exists_sum_smulRight hT
  have hs : ∑ i, f i (y i) = 0 := (finiteRankTrace_sum_smulRight hT f y heq).symm.trans ht
  refine ⟨n, fun i => g.smulRight (y i), fun i => (f i).smulRight (T x), ?_⟩
  simp only [rankOne_commutator _ _ _ _ hg, Finset.sum_sub_distrib, ← Finset.sum_smul, hs,
    zero_smul, sub_zero]
  exact heq

theorem isFiniteRank_of_rankOneProjection {P : Operators 𝕜 X} (hP : IsRankOneProjection P) :
    IsFiniteRank P := by
  change FiniteDimensional 𝕜 (LinearMap.range P.toLinearMap)
  exact Module.rank_lt_aleph0_iff.mp (hP.2.trans_lt (by simp))

theorem finiteRankTrace_rankOneProjection {P : Operators 𝕜 X} (hP : IsRankOneProjection P)
    (hfin : IsFiniteRank P) : FiniteRankTrace P hfin = 1 := by
  let U := LinearMap.range P.toLinearMap
  let : FiniteDimensional 𝕜 U := hfin
  have hid : P.toLinearMap.rangeRestrict.comp U.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rcases x with ⟨x, y, rfl⟩
    exact DFunLike.congr_fun hP.1 y
  have hr : Module.finrank 𝕜 U = 1 := Module.rank_eq_one_iff_finrank_eq_one.mp hP.2
  rw [FiniteRankTrace, hid, LinearMap.trace_id, hr, Nat.cast_one]

theorem rankOneProjection_not_sumOfCommutators_of_trace_necessity
    (h : ∀ (T : Operators 𝕜 X) (hT : IsFiniteRank T), IsSumOfCommutators T →
      FiniteRankTrace T hT = 0) {P : Operators 𝕜 X} (hP : IsRankOneProjection P) :
    ¬ IsSumOfCommutators P := by
  intro hc
  have hfin := isFiniteRank_of_rankOneProjection hP
  exact one_ne_zero ((finiteRankTrace_rankOneProjection hP hfin).symm.trans (h P hfin hc))

end ScalarPlusNuclear.Proofs
