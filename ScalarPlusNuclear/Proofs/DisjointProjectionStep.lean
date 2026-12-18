import ScalarPlusNuclear.Proofs.SeparatedProjection
import ScalarPlusNuclear.Proofs.TraceBlockStep
import Mathlib.RingTheory.Finiteness.Finsupp

noncomputable section

open Set

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private theorem exists_finite_norming (F : Submodule 𝕜 X) [FiniteDimensional 𝕜 F] :
    ∃ (n : ℕ) (g : Fin n → Dual 𝕜 X), (∀ i, ‖g i‖ ≤ 1) ∧
      ∀ f ∈ F, f ≠ 0 → ∃ i, ‖f‖ ≤ 2 * ‖g i f‖ := by
  obtain ⟨n, x, hx, hnet⟩ := exists_finite_norm_net (𝕜 := 𝕜) (X := F) (δ := 1 / 2) (by norm_num)
  choose g hgNorm hgEval using fun i : Fin n => exists_dual_vector'' 𝕜 (x i : X)
  refine ⟨n, g, hgNorm, fun f hf hf0 => ?_⟩
  let f₀ : F := ⟨f, hf⟩
  let y : F := ((‖f‖⁻¹ : ℝ) : 𝕜) • f₀
  have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf0
  have hy : ‖y‖ = 1 := by
    change ‖((‖f‖⁻¹ : ℝ) : 𝕜) • f₀‖ = _
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hfn.le)]
    exact inv_mul_cancel₀ hfn.ne'
  obtain ⟨i, hi⟩ := hnet y hy
  have hd : ‖g i ((x i : X) - (y : X))‖ < 1 / 2 := by
    refine ((g i).le_opNorm _).trans_lt ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (hgNorm i)).trans_lt (by
      change ‖x i - y‖ < _
      rwa [norm_sub_rev])
  have hone : ‖g i (x i : X)‖ = 1 := by
    rw [hgEval, show ‖(x i : X)‖ = 1 from hx i]
    norm_num
  have hTriangle : 1 ≤ ‖g i ((x i : X) - (y : X))‖ + ‖g i (y : X)‖ := by
    rw [← hone, map_sub]
    simpa only [sub_neg_eq_add, sub_add_cancel, norm_neg] using
      norm_sub_le (g i (x i : X) - g i (y : X)) (- g i (y : X))
  have hLow : (1 : ℝ) / 2 ≤ ‖g i (y : X)‖ := by linarith
  change (1 : ℝ) / 2 ≤ ‖g i (((‖f‖⁻¹ : ℝ) : 𝕜) • f)‖ at hLow
  rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hfn.le)] at hLow
  have h := (le_inv_mul_iff₀ hfn).1 hLow
  exact ⟨i, by linarith [show ‖f‖ * (1 / 2 : ℝ) = ‖f‖ / 2 by ring]⟩

private theorem exists_submodule_finrank (hX : ¬ FiniteDimensional 𝕜 X) (d : ℕ) :
    ∃ (U : Submodule 𝕜 X) (_ : FiniteDimensional 𝕜 U), Module.finrank 𝕜 U = d := by
  let I := Module.Free.ChooseBasisIndex 𝕜 X
  let b := Module.Free.chooseBasis 𝕜 X
  have : Infinite I := by
    by_contra! h
    exact hX b.finiteDimensional_of_finite
  let e : Fin d ↪ I := Fin.valEmbedding.trans (Infinite.natEmbedding I)
  let U := Submodule.span 𝕜 (range (b ∘ e : Fin d → X))
  exact ⟨U, FiniteDimensional.span_of_finite 𝕜 (finite_range _),
    (finrank_span_eq_card (b.linearIndependent.comp e e.injective)).trans (Fintype.card_fin d)⟩

theorem exists_disjoint_projection_step (hX : ¬ FiniteDimensional 𝕜 X)
    (P : TraceProjection 𝕜 X) {d : ℕ} (hd : 0 < d) :
    ∃ Q : TraceProjection 𝕜 X, Module.finrank 𝕜 Q.proj.range = d ∧
      P.proj * Q.proj = 0 ∧ Q.proj * P.proj = 0 ∧ ‖Q.proj‖ ≤ 12 * Real.sqrt d := by
  let F := P.proj.range
  have : FiniteDimensional 𝕜 F := P.finiteRank
  obtain ⟨n, g, hgNorm, hg⟩ := exists_finite_norming F
  let L := P.proj.rangeRestrict.prod (ContinuousLinearMap.pi g)
  let Z := L.ker
  have hZ : ¬ FiniteDimensional 𝕜 Z := by
    intro h
    have : FiniteDimensional 𝕜 (X ⧸ Z) := L.toLinearMap.quotKerEquivRange.symm.finiteDimensional
    exact hX (Module.Finite.of_submodule_quotient Z)
  have hZkillP (z : Z) : P.proj z = 0 := by
    have h : L z = 0 := z.property
    exact congrArg (fun p : F × (Fin n → 𝕜) => (p.1 : X)) h
  have hZkillg (z : Z) (i : Fin n) : g i z = 0 := by
    have h : L z = 0 := z.property
    exact congrArg (fun p : F × (Fin n → 𝕜) => p.2 i) h
  obtain ⟨U₀, _, hdim₀⟩ := exists_submodule_finrank hZ d
  let U := U₀.map Z.subtype
  let E := Submodule.equivMapOfInjective Z.subtype Z.subtype_injective U₀
  have : FiniteDimensional 𝕜 U := E.finiteDimensional
  have hdim : Module.finrank 𝕜 U = d := E.finrank_eq.symm.trans hdim₀
  have hUZ : U ≤ Z := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  have hSep (u : X) (hu : u ∈ U) (f : X) (hf : f ∈ F) : ‖u‖ ≤ 3 * ‖u + f‖ := by
    have hNorm : ‖f‖ ≤ 2 * ‖u + f‖ := by
      by_cases hf0 : f = 0
      · simp [hf0]
      obtain ⟨i, hi⟩ := hg f hf hf0
      have hgi : g i (u + f) = g i f := by
        have hc : g i u = 0 := hZkillg ⟨u, hUZ hu⟩ i
        rw [map_add, hc, zero_add]
      rw [← hgi] at hi
      exact hi.trans (mul_le_mul_of_nonneg_left
        (((g i).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hgNorm i))) (by norm_num))
    have hTriangle : ‖u‖ ≤ ‖u + f‖ + ‖f‖ := by simpa using norm_sub_le (u + f) f
    linarith
  obtain ⟨Q, hQQ, hRange, hKill, hQNorm⟩ :=
    exists_projection_killing_of_separation F U (hdim.symm ▸ hd) hSep
  have hRank : IsFiniteRank Q := by
    change FiniteDimensional 𝕜 (LinearMap.range Q.toLinearMap)
    rw [hRange]
    infer_instance
  refine ⟨⟨Q, hRank, hQQ⟩, ?_, ?_, ?_, ?_⟩
  · exact hRange ▸ hdim
  · ext x
    change P.proj (Q x) = 0
    exact hZkillP ⟨Q x, hUZ (hRange ▸ LinearMap.mem_range_self Q.toLinearMap x)⟩
  · ext x
    change Q (P.proj x) = 0
    exact hKill _ (LinearMap.mem_range_self P.proj.toLinearMap x)
  · simpa only [hdim] using hQNorm

end ScalarPlusNuclear.Proofs
