import ScalarPlusNuclear.Proofs.FiniteDimensionalProjection
import Mathlib.Analysis.Normed.Group.Quotient

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Lift a finite-rank projection from the quotient by `F`, using the lower norm bound
for the quotient map on `U`. -/
theorem exists_projection_killing_of_separation (F U : Submodule 𝕜 X)
    [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 U] (hU : 0 < Module.finrank 𝕜 U)
    (hSep : ∀ u ∈ U, ∀ f ∈ F, ‖u‖ ≤ 3 * ‖u + f‖) :
    ∃ P : Operators 𝕜 X, P * P = P ∧ LinearMap.range P.toLinearMap = U ∧
      (∀ f ∈ F, P f = 0) ∧ ‖P‖ ≤ 12 * Real.sqrt (Module.finrank 𝕜 U) := by
  have hF : IsClosed (F : Set X) := F.closed_of_finiteDimensional
  let q := F.mkQL
  let j := q.comp U.subtypeL
  have hqN : ‖q‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact Submodule.Quotient.norm_mk_le F x
  have hjLower (u : U) : ‖u‖ ≤ 3 * ‖j u‖ := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨v, hv, hNorm⟩ := Submodule.Quotient.norm_mk_lt (j u) (ε := ε / 3) (by positivity)
    have hDiff : v - (u : X) ∈ F := (Submodule.Quotient.eq F).mp hv
    have h := hSep (u : X) u.property (v - (u : X)) hDiff
    change ‖u‖ ≤ 3 * ‖(u : X) + (v - (u : X))‖ at h
    rw [show (u : X) + (v - (u : X)) = v by abel] at h
    linarith
  have hjInj : Function.Injective j := by
    intro x y h
    have hx : ‖j (x - y)‖ = 0 := by simp [map_sub, h]
    have hy := hjLower (x - y)
    rw [hx, mul_zero] at hy
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hy (norm_nonneg _)))
  let W := j.range
  let E := LinearEquiv.ofInjective j.toLinearMap hjInj
  have : FiniteDimensional 𝕜 W := LinearMap.finiteDimensional_range j.toLinearMap
  have hWE : Module.finrank 𝕜 W = Module.finrank 𝕜 U := E.finrank_eq.symm
  obtain ⟨R, hRR, hRangeR, hRNorm⟩ := exists_projection_norm_le_four_sqrt W (hWE.symm ▸ hU)
  let r : (X ⧸ F) →L[𝕜] W := R.codRestrict W fun z => hRangeR ▸ LinearMap.mem_range_self R.toLinearMap z
  let a : W →L[𝕜] U := LinearMap.toContinuousLinearMap E.symm.toLinearMap
  let P := U.subtypeL.comp (a.comp (r.comp q))
  have haN : ‖a‖ ≤ 3 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => by
    have hz := hjLower (E.symm z)
    change ‖a z‖ ≤ 3 * ‖((E (E.symm z)) : X ⧸ F)‖ at hz
    rwa [E.apply_symm_apply] at hz
  have hrN : ‖r‖ ≤ ‖R‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => R.le_opNorm z
  have hRfix (z : W) : R z = (z : X ⧸ F) := by
    have hz : (z : X ⧸ F) ∈ LinearMap.range R.toLinearMap := hRangeR.symm ▸ z.property
    obtain ⟨y, hy⟩ := hz
    change R y = (z : X ⧸ F) at hy
    rw [← hy]
    exact DFunLike.congr_fun hRR y
  have hPfix (u : U) : P u = (u : X) := by
    have hr : r (j u) = E u := Subtype.ext (hRfix (E u))
    change (E.symm (r (j u)) : X) = u
    rw [hr, E.symm_apply_apply]
  have hPrange : LinearMap.range P.toLinearMap = U := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact (a (r (q x))).property
    · intro x hx
      exact ⟨x, hPfix ⟨x, hx⟩⟩
  refine ⟨P, ?_, hPrange, ?_, ?_⟩
  · ext x
    change P (P x) = P x
    exact hPfix ⟨P x, hPrange ▸ LinearMap.mem_range_self P.toLinearMap x⟩
  · intro f hf
    have hqf : q f = 0 := (Submodule.Quotient.mk_eq_zero F).mpr hf
    change (a (r (q f)) : X) = 0
    simp only [hqf, map_zero, Submodule.coe_zero]
  · calc
      ‖P‖ ≤ ‖U.subtypeL‖ * ‖a.comp (r.comp q)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖a.comp (r.comp q)‖ := mul_le_of_le_one_left (norm_nonneg _) U.norm_subtypeL_le
      _ ≤ ‖a‖ * ‖r.comp q‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 3 * (‖r‖ * ‖q‖) := mul_le_mul haN (ContinuousLinearMap.opNorm_comp_le _ _)
        (norm_nonneg (r.comp q)) (by norm_num)
      _ ≤ 3 * (‖R‖ * 1) := mul_le_mul_of_nonneg_left
        (mul_le_mul hrN hqN (norm_nonneg _) (norm_nonneg _)) (by norm_num)
      _ ≤ _ := by rw [mul_one, ← hWE]; linarith [mul_le_mul_of_nonneg_left hRNorm (by norm_num : (0 : ℝ) ≤ 3)]

end ScalarPlusNuclear.Proofs
