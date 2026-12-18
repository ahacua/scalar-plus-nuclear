import ScalarPlusNuclear.Construction
import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic

noncomputable section

open TopologicalSpace

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem operator_dist {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A B : E →L[ℝ] F) :
    dist A B = ‖A - B‖ := by
  change ‖-A + B‖ = ‖A - B‖
  rw [← ContinuousLinearMap.opNorm_neg, neg_add, neg_neg, sub_eq_add_neg]

private theorem exists_contraction_pairs (E : Submodule ℝ X) [FiniteDimensional ℝ E]
    (d : ℕ) :
    ∃ L : ℕ → Hilb ℝ d →L[ℝ] E, (∀ k, ‖L k‖ ≤ 1) ∧
      ∀ (T : Hilb ℝ d →L[ℝ] E), ‖T‖ ≤ 1 → ∀ ε > 0, ∃ k, ‖T - L k‖ < ε := by
  let S : Set (Hilb ℝ d →L[ℝ] E) := {T | ‖T‖ ≤ 1}
  have : Nonempty ↥S := ⟨⟨0, ContinuousLinearMap.opNorm_zero.trans_le zero_le_one⟩⟩
  let L := denseSeq ↥S
  refine ⟨fun k => (L k).val, fun k => (L k).property, ?_⟩
  intro T hT ε hε
  have hL : DenseRange L := denseRange_denseSeq ↥S
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hL (⟨T, hT⟩ : ↥S) ε hε
  exact ⟨k, by simpa only [Subtype.dist_eq, operator_dist] using hk⟩

private theorem exists_graph_pairs (E : Submodule ℝ X) [FiniteDimensional ℝ E]
    (d n : ℕ) (hdn : d ≤ 2 * n) :
    ∃ (L : ℕ → Hilb ℝ d →L[ℝ] E) (U : ℕ → Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)),
      (∀ k, ‖L k‖ ≤ 1 ∧ ∀ h, ‖U k h‖ = ‖h‖) ∧
      ∀ (T : Hilb ℝ d →L[ℝ] E) (V : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)),
        ‖T‖ ≤ 1 → (∀ h, ‖V h‖ = ‖h‖) →
        ∀ ε > 0, ∃ k, ‖T - L k‖ < ε ∧ ‖V - U k‖ < ε := by
  let S : Set ((Hilb ℝ d →L[ℝ] E) × (Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n))) := {p |
    ‖p.1‖ ≤ 1 ∧ ∀ h, ‖p.2 h‖ = ‖h‖}
  let V := LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hdn)
  have : Nonempty ↥S := ⟨⟨((0 : Hilb ℝ d →L[ℝ] E), V.toContinuousLinearMap),
    ⟨ContinuousLinearMap.opNorm_zero.trans_le zero_le_one, V.norm_map⟩⟩⟩
  let p := denseSeq ↥S
  refine ⟨fun k => (p k).val.1, fun k => (p k).val.2, fun k => (p k).property, ?_⟩
  intro T U hT hU ε hε
  have hp : DenseRange p := denseRange_denseSeq ↥S
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hp (⟨(T, U), hT, hU⟩ : ↥S) ε hε
  change dist (T, U) (p k).val < ε at hk
  rw [Prod.dist_eq] at hk
  change max (dist T (p k).val.1) (dist U (p k).val.2) < ε at hk
  rw [operator_dist, operator_dist] at hk
  exact ⟨k, (le_max_left _ _).trans_lt hk, (le_max_right _ _).trans_lt hk⟩

private def stageMap (E : Submodule ℝ X) {d : ℕ} (D : Hilb ℝ d →L[ℝ] E) :
    Hilb ℝ d →L[ℝ] X :=
  E.subtypeL.comp D

private theorem stageMap_norm (E : Submodule ℝ X) {d : ℕ} (D : Hilb ℝ d →L[ℝ] E) :
    ‖stageMap E D‖ = ‖D‖ :=
  E.subtypeₗᵢ.norm_toContinuousLinearMap_comp

private theorem stageMap_contracts (E : Submodule ℝ X) {d : ℕ} (D : Hilb ℝ d →L[ℝ] E)
    (hD : ‖D‖ ≤ 1) : IsContractionInto E (stageMap E D) :=
  ⟨(stageMap_norm E D).trans_le hD, fun h => (D h).property⟩

private theorem stageMap_sub_norm (E : Submodule ℝ X) {d : ℕ}
    (D T : Hilb ℝ d →L[ℝ] E) : ‖stageMap E D - stageMap E T‖ = ‖D - T‖ := by
  rw [← stageMap_norm E (D - T)]
  rfl

/-- Entry dimensions depend only on the stage and the list position. -/
def stageListDimension (n k : ℕ) : ℕ :=
  match Encodable.decode (α := Bool × ℕ × ℕ) k with
  | some (kind, d, _) => if 0 < d ∧ d ≤ (if kind then 2 * n else n) then d else 1
  | none => 1

theorem stageListDimension_pos (n k : ℕ) : 0 < stageListDimension n k := by
  have hpos (d m : ℕ) : 0 < (if 0 < d ∧ d ≤ m then d else 1) := by
    split
    · exact (‹0 < d ∧ d ≤ m›).1
    · exact Nat.zero_lt_one
  unfold stageListDimension
  split
  · exact hpos _ _
  · exact Nat.zero_lt_one

theorem exists_stage_list_with_dimensions (E : Submodule ℝ X) [FiniteDimensional ℝ E]
    (n : ℕ) (hn : 0 < n) :
    ∃ l : ℕ → Entry X n, StageList E l ∧ ∀ k, (l k).d = stageListDimension n k := by
  classical
  choose f hf hfd using exists_contraction_pairs E
  choose L U hLU hLUd using exists_graph_pairs E
  let entry (kind : Bool) (d k : ℕ) : Entry X n :=
    if kind then
      if h : 0 < d ∧ d ≤ 2 * n then
        ⟨d, stageMap E (L d n h.2 k), some (U d n h.2 k)⟩
      else ⟨1, 0, none⟩
    else if 0 < d ∧ d ≤ n then ⟨d, stageMap E (f d k), none⟩
    else ⟨1, 0, none⟩
  let l := fun k : ℕ => match Encodable.decode (α := Bool × ℕ × ℕ) k with
    | some (kind, d, k') => entry kind d k'
    | none => ⟨1, 0, none⟩
  have hfallback : (⟨1, 0, none⟩ : Entry X n).allowed E := by
    simp [Entry.allowed, IsContractionInto, Nat.succ_le_of_lt hn]
  have hl (kind : Bool) (d k : ℕ) : l (Encodable.encode (kind, d, k)) = entry kind d k := by
    simp [l, Encodable.encodek]
  have hD (d : ℕ) (D : Hilb ℝ d →L[ℝ] X) (h : IsContractionInto E D) :
      ∃ D₀ : Hilb ℝ d →L[ℝ] E, stageMap E D₀ = D ∧ ‖D₀‖ ≤ 1 := by
    let D₀ := D.codRestrict E h.2
    have heq : stageMap E D₀ = D := rfl
    exact ⟨D₀, heq, by rw [← stageMap_norm E D₀, heq]; exact h.1⟩
  refine ⟨l, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k
    unfold l
    split
    · rename_i kind d j heq
      cases kind
      · by_cases h : 0 < d ∧ d ≤ n
        · have he : entry false d j = ⟨d, stageMap E (f d j), none⟩ := by simp [entry, h]
          rw [he]
          exact ⟨h.1, h.2, stageMap_contracts E (f d j) (hf d j)⟩
        · simpa [entry, h] using hfallback
      · by_cases h : 0 < d ∧ d ≤ 2 * n
        · have hpair := hLU d n h.2 j
          have he : entry true d j =
              ⟨d, stageMap E (L d n h.2 j), some (U d n h.2 j)⟩ := by simp [entry, h]
          rw [he]
          exact ⟨h.1, h.2, stageMap_contracts E _ hpair.1, hpair.2⟩
        · simpa [entry, h] using hfallback
    · exact hfallback
  · intro d D V hg ε hε
    rcases hg with ⟨hd, hdn, hDE, hV⟩
    obtain ⟨D₀, rfl, hD₀⟩ := hD d D hDE
    obtain ⟨j, hDL, hVU⟩ := hLUd d n hdn D₀ V hD₀ hV ε hε
    refine ⟨Encodable.encode (true, d, j), stageMap E (L d n hdn j), U d n hdn j,
      ?_, ?_, hVU⟩
    · rw [hl]
      simp [entry, show 0 < d ∧ d ≤ 2 * n from ⟨hd, hdn⟩]
    · rwa [stageMap_sub_norm]
  · intro d D hd hdn hDE ε hε
    obtain ⟨D₀, rfl, hD₀⟩ := hD d D hDE
    obtain ⟨j, hj⟩ := hfd d D₀ hD₀ ε hε
    refine ⟨Encodable.encode (false, d, j), stageMap E (f d j), ?_, ?_⟩
    · rw [hl]
      simp [entry, show 0 < d ∧ d ≤ n from ⟨hd, hdn⟩]
    · rwa [stageMap_sub_norm]
  · intro k
    unfold l stageListDimension
    split
    · rename_i kind d j heq
      cases kind <;> simp [entry] <;> split <;> rfl
    · rfl

theorem exists_stage_list (E : Submodule ℝ X) [FiniteDimensional ℝ E]
    (n : ℕ) (hn : 0 < n) : ∃ l, StageList (n := n) E l := by
  obtain ⟨l, hl, _⟩ := exists_stage_list_with_dimensions E n hn
  exact ⟨l, hl⟩

end ScalarPlusNuclear.Proofs
