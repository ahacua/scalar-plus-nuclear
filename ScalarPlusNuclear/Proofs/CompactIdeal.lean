import ScalarPlusNuclear.Proofs.CompactOperators
import Mathlib.Analysis.Normed.Module.HahnBanach

noncomputable section

open Set Topology

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem exists_apply_eq_one {x : X} (hx : x ≠ 0) : ∃ f : Dual 𝕜 X, f x = 1 := by
  obtain ⟨g, -, hg⟩ := exists_dual_vector 𝕜 x (norm_ne_zero_iff.mpr hx)
  have hgnz : g x ≠ 0 := by rw [hg]; exact_mod_cast norm_ne_zero_iff.mpr hx
  exact ⟨(g x)⁻¹ • g, inv_mul_cancel₀ hgnz⟩

/-- Express a finite-rank operator using the coordinate functionals on its range. -/
theorem isFiniteRank_exists_sum_smulRight {T : Operators 𝕜 X} (hT : IsFiniteRank T) :
    ∃ (n : ℕ) (f : Fin n → Dual 𝕜 X) (y : Fin n → X), T = ∑ i, (f i).smulRight (y i) := by
  let U := LinearMap.range T.toLinearMap
  have : FiniteDimensional 𝕜 U := hT
  let b := Module.finBasis 𝕜 U
  refine ⟨Module.finrank 𝕜 U, fun i => (LinearMap.toContinuousLinearMap (b.coord i)).comp
    T.rangeRestrict, fun i => (b i : X), ?_⟩
  ext x
  rw [sum_apply]
  change T x = ∑ i, (b.repr (T.rangeRestrict x) i) • (b i : X)
  have hb := congrArg (fun z : U => (z : X)) (b.sum_repr (T.rangeRestrict x))
  simpa only [Submodule.coe_sum, Submodule.coe_smul, ContinuousLinearMap.coe_rangeRestrict,
    Set.rangeFactorization] using hb.symm

theorem isFiniteRank_rankOne (f : Dual 𝕜 X) (y : X) : IsFiniteRank (f.smulRight y) := by
  simpa using isFiniteRank_sum_smulRight ({()} : Finset Unit) (fun _ => f) (fun _ => y)

variable [CompleteSpace X]

theorem compactIsUniqueIdeal_of_sectionNine (hX : SectionNineHypotheses 𝕜 X) :
    CompactIsUniqueIdeal 𝕜 X := by
  let K := compactEndomorphisms 𝕜 X
  have hcompact : ∀ T : Operators 𝕜 X, T ∈ K ↔ IsCompactOperator T := fun _ => Iff.rfl
  refine ⟨K, ⟨?_, ?_, isClosed_setOfPred_isCompactOperator, ?_⟩, hcompact, ?_⟩
  · have : Nontrivial X := by
      by_contra! h
      exact hX.1 (inferInstance : FiniteDimensional 𝕜 X)
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    obtain ⟨f, hf⟩ := exists_apply_eq_one (𝕜 := 𝕜) hx
    apply K.ne_bot_iff.2
    refine ⟨f.smulRight x, isFiniteRank_isCompactOperator (isFiniteRank_rankOne f x), ?_⟩
    intro h
    exact hx (show x = 0 by simpa [hf] using DFunLike.congr_fun h x)
  · intro h
    have hI : (1 : Operators 𝕜 X) ∈ K := h ▸ Submodule.mem_top
    exact hX.1 ((isCompactOperator_id_iff_finiteDimensional (𝕜 := 𝕜)).1 hI)
  · intro A B hB
    exact ⟨((hcompact B).1 hB).clm_comp A, ((hcompact B).1 hB).comp_clm A⟩
  · intro J hJ
    obtain ⟨S, hS, hnz⟩ := J.ne_bot_iff.1 hJ.1
    have hx : ∃ x : X, S x ≠ 0 := by
      by_contra! h
      exact hnz (ContinuousLinearMap.ext h)
    obtain ⟨x, hx⟩ := hx
    obtain ⟨g, hg⟩ := exists_apply_eq_one (𝕜 := 𝕜) hx
    have hRankOne (f : Dual 𝕜 X) (y : X) : f.smulRight y ∈ J := by
      have h := (hJ.2.2.2 (g.smulRight y) (S * f.smulRight x)
        (hJ.2.2.2 (f.smulRight x) S hS).2).1
      have heq : (g.smulRight y) * (S * (f.smulRight x)) = f.smulRight y := by
        ext z
        change g (S (f z • x)) • y = f z • y
        rw [map_smul, map_smul, hg, smul_eq_mul, mul_one]
      exact heq ▸ h
    have hFiniteRank {T : Operators 𝕜 X} (hT : IsFiniteRank T) : T ∈ J := by
      obtain ⟨n, f, y, heq⟩ := isFiniteRank_exists_sum_smulRight hT
      rw [heq]
      exact J.sum_mem fun i _ => hRankOne (f i) (y i)
    have hKJ : K ≤ J := by
      intro T hT
      have happ := (compact_approximable_nuclear hX T).1.2 ((hcompact T).1 hT)
      exact closure_minimal (show {S : Operators 𝕜 X | IsFiniteRank S} ⊆ J from
        fun _ hS => hFiniteRank hS) hJ.2.2.1 happ
    apply le_antisymm ?_ hKJ
    intro T hT
    have hk : T - compactScalar hX T • (1 : Operators 𝕜 X) ∈ K := compact_sub_compactScalar hX T
    have hj := J.sub_mem hT (hKJ hk)
    rw [sub_sub_cancel] at hj
    by_cases ha : compactScalar hX T = 0
    · simpa only [ha, zero_smul, sub_zero] using hk
    · have hI := J.smul_mem (compactScalar hX T)⁻¹ hj
      rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at hI
      exfalso
      apply hJ.2.1
      apply top_unique
      intro U _
      simpa only [mul_one] using (hJ.2.2.2 U 1 hI).1

end ScalarPlusNuclear.Proofs
