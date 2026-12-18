import ScalarPlusNuclear.Proofs.BranchEstimates
import ScalarPlusNuclear.Proofs.StageDensity

noncomputable section

namespace ScalarPlusNuclear.Proofs

theorem betweenBranches_of_estimates (h51 : ScalarPlusNuclear.Lemma51)
    (h71 : ScalarPlusNuclear.Lemma71) (h73 : ScalarPlusNuclear.Proposition73) :
    ScalarPlusNuclear.BetweenBranches := by
  intro r spaces c hc α β hab T
  let C := (c α).K * ‖T‖
  have hB : 0 < r.B := by
    have hM := r.M_ge
    exact div_pos (by linarith) r.κ_pos
  have hC : 0 ≤ C :=
    mul_nonneg (div_nonneg hB.le (c α).η_pos.le) (norm_nonneg _)
  have hπ : PiTwoBound T C := by
    refine ⟨hC, fun d L hL => ?_⟩
    by_cases hd : d = 0
    · subst d
      simpa using hC
    have hd' : 0 < d := Nat.pos_of_ne_zero hd
    let good : Set (Hilb ℝ d →L[ℝ] (spaces α).carrier) :=
      {D | Real.sqrt (∑ a : Fin d, ‖T (D (unitVec ℝ a))‖ ^ 2) ≤ C}
    have hclosed : IsClosed good := isClosed_le (by fun_prop) continuous_const
    apply closure_minimal _ hclosed (finite_stage_contractions_dense (c α) L hL)
    intro D hD
    obtain ⟨i, hi, hDi⟩ := hD
    let n := max i d
    have hn : 0 < n := hi.trans_le (le_max_left _ _)
    have hDn : IsContractionInto ((c α).E n) D :=
      ⟨hDi.1, fun x => construction_stage_le (c α) hi (le_max_left i d) (hDi.2 x)⟩
    apply hclosed.closure_subset
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨k, D', he, hdist⟩ :=
      ((c α).lists n hn).2.2 d D hd' (le_max_right _ _) hDn ε hε
    refine ⟨D', ?_, by rwa [dist_eq_norm]⟩
    have hskips := infinite_skipped_occurrences hc hab n k hn
    have h := (h51 r (spaces α).carrier (c α) n k hn).2 (spaces β).carrier (c β) hskips
    have htrace (e : Entry (spaces α).carrier n) (he' : (c α).entries n k = e) :
        ∀ F : (spaces β).carrier →L[ℝ] Hilb ℝ e.d, CoordinateBound F →
          TraceBound (e.operator ((c α).J n)) T F (c α).K := by
      subst e
      exact h T
    change D' ∈ good
    exact column_bound_of_traceBound D' T (c α).K (htrace ⟨d, D', none⟩ he)
  refine ⟨hπ, ?_⟩
  have hα := (h71 r (spaces α).carrier (c α)).1
  obtain ⟨_, _, h⟩ := h73 r (spaces β).carrier (c β) (spaces α).carrier hα
  exact (h T C hπ).1

end ScalarPlusNuclear.Proofs
