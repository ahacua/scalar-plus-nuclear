import ScalarPlusNuclear.Proofs.FiniteRankCommutators
import Mathlib.Analysis.LocallyConvex.HahnBanach

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X Y : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

theorem isFiniteRank_of_range_le {T : X →L[𝕜] Y} (W : Submodule 𝕜 Y) [FiniteDimensional 𝕜 W]
    (hW : LinearMap.range T.toLinearMap ≤ W) : IsFiniteRank T :=
  FiniteDimensional.of_injective (Submodule.inclusion hW) (Submodule.inclusion_injective hW)

theorem isFiniteRank_add {T U : X →L[𝕜] Y} (hT : IsFiniteRank T) (hU : IsFiniteRank U) :
    IsFiniteRank (T + U) := by
  have : FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap) := hT
  have : FiniteDimensional 𝕜 (LinearMap.range U.toLinearMap) := hU
  exact isFiniteRank_of_range_le _ (LinearMap.range_add_le T.toLinearMap U.toLinearMap)

theorem isFiniteRank_smul {T : X →L[𝕜] Y} (hT : IsFiniteRank T) (a : 𝕜) :
    IsFiniteRank (a • T) := by
  have : FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap) := hT
  apply isFiniteRank_of_range_le (LinearMap.range T.toLinearMap)
  rintro y ⟨x, rfl⟩
  exact ⟨a • x, map_smul T a x⟩

theorem finiteRankTrace_smul {T : Operators 𝕜 X} (a : 𝕜) (hT : IsFiniteRank T) :
    FiniteRankTrace (a • T) (isFiniteRank_smul hT a) = a * FiniteRankTrace T hT := by
  obtain ⟨n, f, y, heq⟩ := isFiniteRank_exists_sum_smulRight hT
  have heq' : a • T = ∑ i, (a • f i).smulRight (y i) := by
    rw [heq, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ext x
    exact (mul_smul a (f i x) (y i)).symm
  rw [finiteRankTrace_sum_smulRight hT f y heq,
    finiteRankTrace_sum_smulRight (isFiniteRank_smul hT a) _ y heq', Finset.mul_sum]
  rfl

/-- A factorization through a finite-dimensional space computes the finite-rank trace. -/
theorem finiteRankTrace_comp_of_finiteDimensional [FiniteDimensional 𝕜 Y]
    (A : Y →L[𝕜] X) (B : X →L[𝕜] Y) (h : IsFiniteRank (A.comp B)) :
    FiniteRankTrace (A.comp B) h = LinearMap.trace 𝕜 Y (B.toLinearMap.comp A.toLinearMap) := by
  let W := LinearMap.range A.toLinearMap
  have hW : LinearMap.range (A.comp B).toLinearMap ≤ W := fun _ ⟨x, hx⟩ => ⟨B x, hx⟩
  rw [finiteRankTrace_on_superspace h W hW]
  let P := A.toLinearMap.rangeRestrict
  let Q := B.toLinearMap.comp W.subtype
  have hPQ : (Submodule.inclusion hW).comp ((A.comp B).toLinearMap.rangeRestrict.comp W.subtype) =
      P.comp Q := by
    ext w
    rfl
  rw [hPQ, LinearMap.trace_comp_comm' Q P]
  rfl

/-- A finite-rank map is supported by a finite-rank projection on both sides. -/
theorem exists_projection_supporting_finiteRank {T : Operators 𝕜 X} (hT : IsFiniteRank T) :
    ∃ P : Operators 𝕜 X, IsFiniteRank P ∧ P * P = P ∧ P * T = T ∧ T * P = T := by
  let K := T.ker
  have : FiniteDimensional 𝕜 T.range := hT
  have hK : K.ClosedComplemented := T.ker_closedComplemented_of_finiteDimensional_range
  obtain ⟨p, hp⟩ := hK
  let q : Operators 𝕜 X := 1 - K.subtypeL.comp p
  have hq (x : X) : q x = x - (p x : X) := rfl
  have hq0 (x : K) : q x = 0 := by rw [hq, hp]; exact sub_self _
  have hpq (x : X) : p (q x) = 0 := by rw [hq, map_sub, hp, sub_self]
  have hqFinite : IsFiniteRank q := by
    have h : K ≤ q.toLinearMap.ker := fun x hx => hq0 ⟨x, hx⟩
    have : FiniteDimensional 𝕜 (X ⧸ K) := T.toLinearMap.quotKerEquivRange.symm.finiteDimensional
    have hLift : q.toLinearMap = (K.liftQ q.toLinearMap h).comp K.mkQ := (K.liftQ_mkQ _ _).symm
    unfold IsFiniteRank
    rw [hLift, LinearMap.range_comp, Submodule.range_mkQ, Submodule.map_top]
    infer_instance
  let R := p.comp T
  let V := R.range
  have : FiniteDimensional 𝕜 V := by
    change FiniteDimensional 𝕜 (LinearMap.range (p.toLinearMap.comp T.toLinearMap))
    rw [LinearMap.range_comp]
    infer_instance
  obtain ⟨v, hv⟩ := Submodule.ClosedComplemented.of_finiteDimensional V
  let k := V.subtypeL.comp (v.comp p)
  let P : Operators 𝕜 X := q + K.subtypeL.comp k
  have hk (x : X) : k x = (v (p x) : K) := rfl
  have hP (x : X) : P x = q x + (k x : X) := rfl
  have hkq (x : X) : k (q x) = 0 := by rw [hk, hpq, map_zero]; rfl
  have hkk (x : X) : k (k x : X) = k x := by
    have h : k x ∈ V := (v (p x)).property
    rw [hk, hp, hv ⟨k x, h⟩]
  have hkT (x : X) : k (T x) = p (T x) := by
    rw [hk, hv ⟨p (T x), ⟨x, rfl⟩⟩]
  have hKRank : IsFiniteRank (K.subtypeL.comp k) := by
    apply isFiniteRank_of_range_le (V.map K.subtype)
    rintro _ ⟨x, rfl⟩
    exact ⟨k x, (v (p x)).property, rfl⟩
  refine ⟨P, isFiniteRank_add hqFinite hKRank, ?_, ?_, ?_⟩
  · ext x
    change P (P x) = P x
    rw [hP (P x), hP x, map_add, map_add, hkq, hq0, hkk]
    have hqq : q (q x) = q x := by rw [hq (q x), hpq]; simp
    simp [hqq]
  · ext x
    change P (T x) = T x
    rw [hP, hq, hkT, sub_add_cancel]
  · ext x
    change T (P x) = T x
    have hk0 : T (k x) = 0 := (k x).property
    have hp0 : T (p x) = 0 := (p x).property
    rw [hP, map_add, hk0, add_zero, hq, map_sub, hp0, sub_zero]

end ScalarPlusNuclear.Proofs
