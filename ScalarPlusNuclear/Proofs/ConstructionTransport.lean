import ScalarPlusNuclear.Construction
import Mathlib.Tactic

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem quotientStep_map {d : ℕ} {b : ACBlock d} {η : ℝ}
    {D : Hilb ℝ d →L[ℝ] X} {P Q : Submodule ℝ X}
    (e : X →ₗᵢ[ℝ] Y) (h : QuotientStep η b D P Q) :
    QuotientStep η b (e.toContinuousLinearMap.comp D)
      (P.map e.toLinearMap) (Q.map e.toLinearMap) := by
  obtain ⟨hD, hDP, C, hspan, hrel, hnorm⟩ := h
  refine ⟨e.norm_toContinuousLinearMap_comp.trans_le hD, fun h => ⟨D h, hDP h, rfl⟩,
    e.toLinearMap.comp C, ?_, ?_, ?_⟩
  · rw [hspan, Submodule.map_sup, LinearMap.range_comp]
  · intro v hv
    change e (C v) = η • e (D (b.adjoint v))
    rw [hrel v hv, map_smul]
  · rintro _ ⟨x, hx, rfl⟩ y
    change ‖e x + e (C y)‖ = ⨅ v : b.V,
      ‖e x - η • e (D (b.adjoint v.val))‖ + meanL1 (y + v.val)
    simp only [← map_smul, ← map_sub, ← map_add, e.norm_map, hnorm x hx]

/-- An isometric inclusion changes the first map on a list entry and retains its tag. -/
def entryMap {n : ℕ} (e : X →ₗᵢ[ℝ] Y) (a : Entry X n) : Entry Y n :=
  ⟨a.d, e.toContinuousLinearMap.comp a.L, a.U⟩

theorem entryMap_operator {n : ℕ} (e : X →ₗᵢ[ℝ] Y) (a : Entry X n)
    (J : Hilb ℝ (2 * n) →L[ℝ] X) :
    (entryMap e a).operator (e.toContinuousLinearMap.comp J) =
      e.toContinuousLinearMap.comp (a.operator J) := by
  obtain ⟨d, L, U⟩ := a
  cases U <;> ext h <;> simp [entryMap, Entry.operator] <;> rfl

private theorem contractionInto_map {d : ℕ} (e : X →ₗᵢ[ℝ] Y) (P : Submodule ℝ X)
    (L : Hilb ℝ d →L[ℝ] X) (h : IsContractionInto P L) :
    IsContractionInto (P.map e.toLinearMap) (e.toContinuousLinearMap.comp L) :=
  ⟨e.norm_toContinuousLinearMap_comp.trans_le h.1, fun x => ⟨L x, h.2 x, rfl⟩⟩

private theorem contractionInto_from_map {d : ℕ} (e : X →ₗᵢ[ℝ] Y) (P : Submodule ℝ X)
    (L : Hilb ℝ d →L[ℝ] Y) (h : IsContractionInto (P.map e.toLinearMap) L) :
    ∃ L₀ : Hilb ℝ d →L[ℝ] X, L = e.toContinuousLinearMap.comp L₀ ∧ IsContractionInto P L₀ := by
  have hL (x : Hilb ℝ d) : L x ∈ LinearMap.range e.toLinearMap := by
    obtain ⟨y, hy, he⟩ := h.2 x
    exact ⟨y, he⟩
  let L₀ := e.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (L.codRestrict (LinearMap.range e.toLinearMap) hL)
  have heq (x : Hilb ℝ d) : e (L₀ x) = L x := e.equivRange.apply_symm_apply ⟨L x, hL x⟩
    |> congrArg Subtype.val
  have hL₀ : L = e.toContinuousLinearMap.comp L₀ := by
    ext x
    exact (heq x).symm
  refine ⟨L₀, hL₀, ?_, ?_⟩
  · exact e.norm_toContinuousLinearMap_comp.symm.trans_le (hL₀ ▸ h.1)
  · intro x
    obtain ⟨y, hy, he⟩ := h.2 x
    exact e.injective (he.trans (heq x).symm) ▸ hy

private theorem comp_sub_norm {d : ℕ} (e : X →ₗᵢ[ℝ] Y) (L M : Hilb ℝ d →L[ℝ] X) :
    ‖e.toContinuousLinearMap.comp L - e.toContinuousLinearMap.comp M‖ = ‖L - M‖ := by
  rw [← ContinuousLinearMap.comp_sub]
  exact e.norm_toContinuousLinearMap_comp

theorem stageList_map {n : ℕ} {P : Submodule ℝ X} {s : ℕ → Entry X n}
    (e : X →ₗᵢ[ℝ] Y) (hs : StageList P s) :
    StageList (P.map e.toLinearMap) (fun k => entryMap e (s k)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    change (entryMap e (s k)).allowed _
    have h := hs.1 k
    cases hu : (s k).U with
    | none =>
      simp only [Entry.allowed, hu] at h
      simp only [Entry.allowed, entryMap, hu]
      exact ⟨h.1, h.2.1, contractionInto_map e P _ h.2.2⟩
    | some U =>
      simp only [Entry.allowed, hu, GraphPair] at h
      simp only [Entry.allowed, entryMap, hu, GraphPair]
      exact ⟨h.1, h.2.1, contractionInto_map e P _ h.2.2.1, h.2.2.2⟩
  · intro d L U hpair ε hε
    obtain ⟨L₀, rfl, h₀⟩ := contractionInto_from_map e P L hpair.2.2.1
    obtain ⟨k, L', U', he, hL, hU⟩ := hs.2.1 d L₀ U
      ⟨hpair.1, hpair.2.1, h₀, hpair.2.2.2⟩ ε hε
    refine ⟨k, e.toContinuousLinearMap.comp L', U', ?_, ?_, hU⟩
    · change entryMap e (s k) = _
      rw [he]
      rfl
    · rwa [comp_sub_norm]
  · intro d L hd hdn hL ε hε
    obtain ⟨L₀, rfl, h₀⟩ := contractionInto_from_map e P L hL
    obtain ⟨k, L', he, hh⟩ := hs.2.2 d L₀ hd hdn h₀ ε hε
    refine ⟨k, e.toContinuousLinearMap.comp L', ?_, ?_⟩
    · change entryMap e (s k) = _
      rw [he]
      rfl
    · rwa [comp_sub_norm]

end ScalarPlusNuclear.Proofs
