import ScalarPlusNuclear.Proofs.CompactOperators
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

noncomputable section

open ContinuousLinearMap

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private theorem projection_fixes_range {P : Operators 𝕜 X} (hP : P * P = P)
    (x : LinearMap.range P.toLinearMap) : P x = (x : X) := by
  obtain ⟨y, hy⟩ := x.property
  change P y = (x : X) at hy
  rw [← hy]
  exact DFunLike.congr_fun hP y

theorem isFiniteRank_of_compact_projection {P : Operators 𝕜 X} (hP : P * P = P)
    (hc : IsCompactOperator P) : IsFiniteRank P := by
  let U := LinearMap.range P.toLinearMap
  have hId : ⇑(P.rangeRestrict.comp (P.comp U.subtypeL)) = (_root_.id : U → U) := by
    funext x
    apply Subtype.ext
    change P (P x) = (x : X)
    rw [projection_fixes_range hP x, projection_fixes_range hP x]
  have h : IsCompactOperator ⇑(P.rangeRestrict.comp (P.comp U.subtypeL)) :=
    (hc.comp_clm U.subtypeL).clm_comp P.rangeRestrict
  exact (isCompactOperator_id_iff_finiteDimensional (𝕜 := 𝕜)).1 (hId ▸ h)

theorem projection_or_complement_finiteRank [CompleteSpace X] (hX : SectionNineHypotheses 𝕜 X)
    {P : Operators 𝕜 X} (hP : P * P = P) :
    IsFiniteRank P ∨ IsFiniteRank (ContinuousLinearMap.id 𝕜 X - P) := by
  let χ := scalarCharacter hX
  have hχ : χ P * χ P = χ P := by rw [← map_mul, hP]
  have hmul : χ P * (χ P - 1) = 0 := by rw [mul_sub, hχ, mul_one, sub_self]
  rcases mul_eq_zero.mp hmul with hzero | hone
  · left
    apply isFiniteRank_of_compact_projection hP
    have h := compact_sub_compactScalar hX P
    change compactScalar hX P = 0 at hzero
    simpa only [hzero, zero_smul, sub_zero] using h
  · right
    change IsFiniteRank ((1 : Operators 𝕜 X) - P)
    apply isFiniteRank_of_compact_projection (IsIdempotentElem.one_sub hP)
    have h := compact_sub_compactScalar hX P
    have h' : compactScalar hX P = 1 := sub_eq_zero.mp hone
    rw [h', one_smul] at h
    have hn : IsCompactOperator ⇑(-(P - 1)) := h.neg
    rwa [neg_sub] at hn

/-- Trace of the compression obtained by applying `P` after a map on its range. -/
def compressionTrace (P : Operators 𝕜 X) (hP : IsFiniteRank P) : Operators 𝕜 X →L[𝕜] 𝕜 := by
  let U := LinearMap.range P.toLinearMap
  have : FiniteDimensional 𝕜 U := hP
  let tr : (U →L[𝕜] U) →L[𝕜] 𝕜 :=
    LinearMap.toContinuousLinearMap ((LinearMap.trace 𝕜 U).comp (ContinuousLinearMap.coeLM 𝕜))
  exact tr.comp (((ContinuousLinearMap.compL 𝕜 U X U).flip U.subtypeL).comp
    (ContinuousLinearMap.compL 𝕜 X X U P.rangeRestrict))

private theorem compressionTrace_apply (P : Operators 𝕜 X) (hP : IsFiniteRank P)
    (T : Operators 𝕜 X) :
    compressionTrace P hP T = LinearMap.trace 𝕜 (LinearMap.range P.toLinearMap)
      ((P.rangeRestrict.comp (T.comp (LinearMap.range P.toLinearMap).subtypeL)).toLinearMap) := rfl

theorem compressionTrace_rankOne (P : Operators 𝕜 X) (hP : IsFiniteRank P)
    (f : Dual 𝕜 X) (y : X) : compressionTrace P hP (f.smulRight y) = f (P y) := by
  have : FiniteDimensional 𝕜 (LinearMap.range P.toLinearMap) := hP
  rw [compressionTrace_apply]
  have h : (P.rangeRestrict.comp ((f.smulRight y).comp
      (LinearMap.range P.toLinearMap).subtypeL)).toLinearMap =
      (f.toLinearMap.comp (LinearMap.range P.toLinearMap).subtype).smulRight (P.rangeRestrict y) := by
    ext x
    change P (f x • y) = f x • P y
    exact map_smul P _ _
  rw [h, LinearMap.trace_smulRight]
  rfl

private theorem compressionTrace_projection (P : Operators 𝕜 X) (hP : IsFiniteRank P)
    (hPP : P * P = P) :
    compressionTrace P hP P = (Module.finrank 𝕜 (LinearMap.range P.toLinearMap) : 𝕜) := by
  have : FiniteDimensional 𝕜 (LinearMap.range P.toLinearMap) := hP
  rw [compressionTrace_apply]
  have h : (P.rangeRestrict.comp (P.comp (LinearMap.range P.toLinearMap).subtypeL)).toLinearMap =
      LinearMap.id := by
    ext x
    change P (P x) = (x : X)
    rw [projection_fixes_range hPP x, projection_fixes_range hPP x]
  rw [h, LinearMap.trace_id]

/-- Apply Banach–Steinhaus on the compact ideal to the normalized compression traces. -/
private theorem uniform_compressionTrace [CompleteSpace X] (hX : SectionNineHypotheses 𝕜 X) :
    ∃ a : ℝ, 0 < a ∧ ∀ (P : Operators 𝕜 X) (hP : IsFiniteRank P)
      (T : Operators 𝕜 X), IsCompactOperator T →
      ‖compressionTrace P hP T‖ ≤ a * ‖P‖ * ‖T‖ := by
  let K := compactEndomorphisms 𝕜 X
  let ψ : {P : Operators 𝕜 X // IsFiniteRank P} → K →L[𝕜] 𝕜 := fun P =>
    ((‖(P : Operators 𝕜 X)‖⁻¹ : ℝ) : 𝕜) • (compressionTrace P P.property).comp K.subtypeL
  have hpoint : ∀ T : K, ∃ C : ℝ, ∀ P, ‖ψ P T‖ ≤ C := by
    intro T
    obtain ⟨f, y, hR⟩ := isCompactOperator_isNuclear hX
      (show IsCompactOperator (T : Operators 𝕜 X) from T.property)
    let cost := ∑' i, ‖f i‖ * ‖y i‖
    refine ⟨cost, ?_⟩
    intro P
    have hsum := (compressionTrace P P.property).hasSum hR.2
    have hbound : ‖compressionTrace P P.property (T : Operators 𝕜 X)‖ ≤
        ‖(P : Operators 𝕜 X)‖ * cost := by
      apply hsum.norm_le_of_bounded ((hR.1.hasSum).mul_left ‖(P : Operators 𝕜 X)‖)
      intro i
      rw [compressionTrace_rankOne, ← mul_assoc, mul_comm ‖(P : Operators 𝕜 X)‖ (‖f i‖), mul_assoc]
      exact ((f i).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((P : Operators 𝕜 X).le_opNorm _) (norm_nonneg _))
    by_cases hp : (P : Operators 𝕜 X) = 0
    · have hcost : 0 ≤ cost := tsum_nonneg fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      simpa [ψ, hp] using hcost
    · have hp' : 0 < ‖(P : Operators 𝕜 X)‖ := norm_pos_iff.mpr hp
      change ‖((‖(P : Operators 𝕜 X)‖⁻¹ : ℝ) : 𝕜) •
        compressionTrace P P.property (T : Operators 𝕜 X)‖ ≤ cost
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hp'.le)]
      exact (inv_mul_le_iff₀ hp').2 hbound
  obtain ⟨C, hC⟩ := banach_steinhaus (E := ↥K) (F := 𝕜) (σ₁₂ := RingHom.id 𝕜) (g := ψ) hpoint
  let a := max C 1
  have ha : 0 < a := zero_lt_one.trans_le (le_max_right C 1)
  refine ⟨a, ha, ?_⟩
  intro P hP T hT
  let P' : {P : Operators 𝕜 X // IsFiniteRank P} := ⟨P, hP⟩
  let T' : K := ⟨T, hT⟩
  have h := ContinuousLinearMap.le_opNorm (𝕜 := 𝕜) (σ₁₂ := RingHom.id 𝕜) (ψ P') T'
  have h' : ‖ψ P' T'‖ ≤ a * ‖T‖ := h.trans <|
    mul_le_mul_of_nonneg_right ((hC P').trans (le_max_left C 1)) (norm_nonneg T)
  by_cases hp : P = 0
  · have hex : compressionTrace P hP T = 0 := by
      rw [compressionTrace_apply]
      have hzero : (P.rangeRestrict.comp (T.comp (LinearMap.range P.toLinearMap).subtypeL)).toLinearMap = 0 := by
        ext x
        change P (T x) = 0
        simp [hp]
      rw [hzero, map_zero]
    rw [hex]
    simp [hp]
  · have hp' : 0 < ‖P‖ := norm_pos_iff.mpr hp
    change ‖((‖P‖⁻¹ : ℝ) : 𝕜) • compressionTrace P hP T‖ ≤ a * ‖T‖ at h'
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hp'.le)] at h'
    have h'' := (inv_mul_le_iff₀ hp').1 h'
    convert h'' using 1
    ring

theorem projectionEstimates {𝕜 : Type} [RCLike 𝕜] : ScalarPlusNuclear.ProjectionEstimates 𝕜 := by
  intro X _ _ _ hX
  obtain ⟨a, ha, hbound⟩ := uniform_compressionTrace hX
  refine ⟨a, ha, fun P hPP => ⟨projection_or_complement_finiteRank hX hPP, ?_⟩⟩
  intro hP
  have h := hbound P hP P (isFiniteRank_isCompactOperator hP)
  rw [compressionTrace_projection P hP hPP, RCLike.norm_natCast] at h
  simpa only [pow_two, mul_assoc] using h

theorem projectionEstimatesReal : ScalarPlusNuclear.ProjectionEstimates ℝ := projectionEstimates

theorem projectionEstimatesComplex : ScalarPlusNuclear.ProjectionEstimates ℂ := projectionEstimates

end ScalarPlusNuclear.Proofs
