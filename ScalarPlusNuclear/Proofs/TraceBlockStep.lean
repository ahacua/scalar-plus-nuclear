import ScalarPlusNuclear.Proofs.FiniteRankBlocks
import ScalarPlusNuclear.Proofs.ApproximationProperty
import ScalarPlusNuclear.Proofs.SummingIdentity

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Infinite-dimensional spaces have arbitrarily small finite-rank operators with trace one. -/
theorem exists_finiteRank_trace_one_norm_le (hX : ¬ FiniteDimensional 𝕜 X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : Operators 𝕜 X) (hT : IsFiniteRank T), FiniteRankTrace T hT = 1 ∧ ‖T‖ ≤ ε := by
  have hRatio : ∃ (T : Operators 𝕜 X) (hT : IsFiniteRank T), ε⁻¹ * ‖T‖ < ‖FiniteRankTrace T hT‖ := by
    by_contra! h
    have hC : 0 < ε⁻¹ := inv_pos.mpr hε
    exact hX (finiteDimensional_of_piTwoBound_identity hC (piTwoBound_identity_of_trace_bound hC.le h))
  obtain ⟨T, hT, hr⟩ := hRatio
  let a := FiniteRankTrace T hT
  have hapos : 0 < ‖a‖ := (mul_nonneg (inv_nonneg.mpr hε.le) (norm_nonneg _)).trans_lt hr
  have ha : a ≠ 0 := norm_pos_iff.mp hapos
  refine ⟨a⁻¹ • T, isFiniteRank_smul hT a⁻¹, ?_, ?_⟩
  · rw [finiteRankTrace_smul a⁻¹ hT, inv_mul_cancel₀ ha]
  · rw [norm_smul, norm_inv, ← div_eq_inv_mul]
    exact le_of_lt ((div_lt_iff₀ hapos).2 ((inv_mul_lt_iff₀ hε).1 hr))

structure TraceProjection (𝕜 X : Type) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] where
  proj : Operators 𝕜 X
  finiteRank : IsFiniteRank proj
  idempotent : proj * proj = proj

def TraceProjection.zero : TraceProjection 𝕜 X := ⟨0, by simpa using
  (isFiniteRank_sum_smulRight (∅ : Finset Unit) (fun _ => (0 : Dual 𝕜 X)) (fun _ => (0 : X))), by simp⟩

structure TraceBlockStep (P : TraceProjection 𝕜 X) (ε : ℝ) where
  next : TraceProjection 𝕜 X
  term : Operators 𝕜 X
  term_finiteRank : IsFiniteRank term
  trace_one : FiniteRankTrace term term_finiteRank = 1
  norm_le : ‖term‖ ≤ ε
  left : P.proj * next.proj = P.proj
  right : next.proj * P.proj = P.proj
  term_prev : term * P.proj = 0
  next_term : next.proj * term = term

theorem exists_traceBlockStep (hX : ¬ FiniteDimensional 𝕜 X) (P : TraceProjection 𝕜 X)
    {ε : ℝ} (hε : 0 < ε) : Nonempty (TraceBlockStep P ε) := by
  let U := P.proj.ker
  let u : U →L[𝕜] X := U.subtypeL
  have hp (x : X) : P.proj (P.proj x) = P.proj x := DFunLike.congr_fun P.idempotent x
  let q : X →L[𝕜] U := ((1 : Operators 𝕜 X) - P.proj).codRestrict U fun x => by
    change P.proj (x - P.proj x) = 0
    rw [map_sub, hp, sub_self]
  have hq (x : X) : (q x : X) = x - P.proj x := rfl
  have hqu (y : U) : q (u y) = y := by
    apply Subtype.ext
    change (y : X) - P.proj y = (y : X)
    have h : P.proj y = 0 := y.property
    rw [h, sub_zero]
  have hqP (x : X) : q (P.proj x) = 0 := by
    apply Subtype.ext
    rw [hq, hp, sub_self]
    rfl
  have hUP : ¬ FiniteDimensional 𝕜 U := by
    intro hU
    have : FiniteDimensional 𝕜 P.proj.range := P.finiteRank
    let k := P.proj.rangeRestrict.toLinearMap.prod q.toLinearMap
    apply hX (FiniteDimensional.of_injective k ?_)
    intro x y h
    have he1 : P.proj x = P.proj y := congrArg (fun (z : P.proj.range × U) => (z.1 : X)) h
    have he2 : x - P.proj x = y - P.proj y := congrArg (fun (z : P.proj.range × U) => (z.2 : X)) h
    rwa [he1, sub_left_inj] at he2
  have hδ : 0 < ε / (1 + ‖q‖) := by positivity
  obtain ⟨S, hS, hTrace, hSmall⟩ := exists_finiteRank_trace_one_norm_le hUP hδ
  let V := S.range
  have : FiniteDimensional 𝕜 V := hS
  let a : V →L[𝕜] X := u.comp V.subtypeL
  let b : X →L[𝕜] V := S.rangeRestrict.comp q
  let T : Operators 𝕜 X := a.comp b
  have hT (x : X) : T x = u (S (q x)) := rfl
  have hRankT : IsFiniteRank T := by
    apply isFiniteRank_of_range_le (LinearMap.range a.toLinearMap)
    rintro _ ⟨x, rfl⟩
    exact ⟨b x, rfl⟩
  have hTraceT : FiniteRankTrace T hRankT = 1 := by
    rw [finiteRankTrace_comp_of_finiteDimensional a b hRankT, ← hTrace]
    have hba : b.toLinearMap.comp a.toLinearMap = S.toLinearMap.rangeRestrict.comp V.subtype := by
      ext y
      change (S (q (u y)) : X) = (S y : X)
      rw [hqu]
    rw [hba]
    rfl
  have hSmallT : ‖T‖ ≤ ε := by
    change ‖u.comp (S.comp q)‖ ≤ ε
    calc
      _ ≤ ‖u‖ * ‖S.comp q‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖S.comp q‖ := mul_le_of_le_one_left (norm_nonneg _) U.norm_subtypeL_le
      _ ≤ ‖S‖ * ‖q‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (ε / (1 + ‖q‖)) * (1 + ‖q‖) := mul_le_mul hSmall (by linarith) (norm_nonneg _) hδ.le
      _ = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨R, hR, hRR, hRS, -⟩ := exists_projection_supporting_finiteRank hS
  let R₀ : Operators 𝕜 X := u.comp (R.comp q)
  have hR₀ (x : X) : R₀ x = u (R (q x)) := rfl
  have hRankR₀ : IsFiniteRank R₀ := by
    have : FiniteDimensional 𝕜 R.range := hR
    apply isFiniteRank_of_range_le (R.range.map u.toLinearMap)
    rintro _ ⟨x, rfl⟩
    exact ⟨R (q x), ⟨q x, rfl⟩, rfl⟩
  have hpR : P.proj * R₀ = 0 := by
    ext x
    exact (R (q x)).property
  have hRp : R₀ * P.proj = 0 := by
    ext x
    change R₀ (P.proj x) = 0
    simp only [hR₀, hqP, map_zero]
  have hR₀R₀ : R₀ * R₀ = R₀ := by
    ext x
    change R₀ (R₀ x) = R₀ x
    rw [hR₀ (R₀ x), hR₀ x, hqu]
    exact congrArg u (DFunLike.congr_fun hRR (q x))
  have hpT : P.proj * T = 0 := by
    ext x
    exact (S (q x)).property
  have hTp : T * P.proj = 0 := by
    ext x
    change T (P.proj x) = 0
    simp only [hT, hqP, map_zero]
  have hR₀T : R₀ * T = T := by
    ext x
    change R₀ (T x) = T x
    rw [hR₀, hT, hqu]
    exact congrArg u (DFunLike.congr_fun hRS (q x))
  let next : TraceProjection 𝕜 X :=
    ⟨P.proj + R₀, isFiniteRank_add P.finiteRank hRankR₀, by
      rw [add_mul, mul_add, mul_add, P.idempotent, hpR, hRp, hR₀R₀, add_zero, zero_add]⟩
  refine ⟨⟨next, T, hRankT, hTraceT, hSmallT, ?_, ?_, hTp, ?_⟩⟩
  · change P.proj * (P.proj + R₀) = P.proj
    rw [mul_add, P.idempotent, hpR, add_zero]
  · change (P.proj + R₀) * P.proj = P.proj
    rw [add_mul, P.idempotent, hRp, add_zero]
  · change (P.proj + R₀) * T = T
    rw [add_mul, hpT, hR₀T, zero_add]

end ScalarPlusNuclear.Proofs
