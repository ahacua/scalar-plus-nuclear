import ScalarPlusNuclear.Proofs.ScalarReduction
import ScalarPlusNuclear.Proofs.StageDensity
import ScalarPlusNuclear.Proofs.Summing

noncomputable section

open Filter Topology

namespace ScalarPlusNuclear.Proofs

/-- Lemma 6.1 provides one bounded sequence of stage scalars. A convergent subsequence
gives a single scalar valid for all finite-dimensional tests in Proposition 6.2. -/
theorem proposition62_of_scalar_and_graph_bounds (h61 : ScalarPlusNuclear.Lemma61)
    (h52 : ScalarPlusNuclear.Corollary52) : ScalarPlusNuclear.Proposition62 := by
  intro r X _ _ _ c T
  choose a hbound hcol using fun n : ℕ => h61 r X c T (n + 1) (Nat.succ_pos n)
  have ha (n : ℕ) : a n ∈ Set.Icc (-(2 * ‖T‖)) (2 * ‖T‖) :=
    abs_le.mp (hbound n)
  obtain ⟨limit, _, σ, hσmono, hσ⟩ := isCompact_Icc.tendsto_subseq ha
  refine ⟨limit, ?_, ?_⟩
  · have hK : 0 ≤ c.K := by
      unfold Construction.K ACRun.B
      have hM := r.M_ge
      have hκ := r.κ_pos
      have hη := c.η_pos
      positivity
    positivity
  intro d L hL
  let F (t : ℝ) (M : Hilb ℝ d →L[ℝ] X) :=
    Real.sqrt (∑ i : Fin d, ‖(T - t • ContinuousLinearMap.id ℝ X) (M (unitVec ℝ i))‖ ^ 2)
  have hcont (M : Hilb ℝ d →L[ℝ] X) : Continuous (fun t => F t M) := by
    unfold F
    fun_prop
  have hStage (M : Hilb ℝ d →L[ℝ] X) (n : ℕ) (hn : 0 < n)
      (hM : IsContractionInto (c.E n) M) : F limit M ≤ 90 * c.K * ‖T‖ := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have ht : Tendsto (fun k => F (a (σ k)) M) atTop (𝓝 (F limit M)) :=
      (hcont M).continuousAt.tendsto.comp hσ
    refine le_of_tendsto ht ?_
    filter_upwards [(tendsto_atTop.mp hσmono.tendsto_atTop) (max n d)] with k hk
    have hn' : n ≤ σ k := (le_max_left n d).trans hk
    have hd' : d ≤ σ k + 1 := (le_max_right n d).trans (hk.trans (Nat.le_succ _))
    exact summing_bound_at_stage h52 c T (Nat.succ_pos _) (hcol (σ k)) hd' M
      ⟨hM.1, fun u => construction_stages_monotone c hn' (hM.2 u)⟩
  have hClosed : IsClosed {M : Hilb ℝ d →L[ℝ] X | F limit M ≤ 90 * c.K * ‖T‖} :=
    isClosed_le (by unfold F; fun_prop) continuous_const
  apply closure_minimal _ hClosed (finite_stage_contractions_dense c L hL)
  intro M hM
  obtain ⟨n, hn, hM⟩ := hM
  exact hStage M n hn hM

/-- The stage scalar and graph estimates imply the two summing bounds of Lemma 7.2. -/
theorem lemma72_of_scalar_and_graph_bounds (h61 : ScalarPlusNuclear.Lemma61)
    (h52 : ScalarPlusNuclear.Corollary52) : ScalarPlusNuclear.Lemma72 :=
  lemma72_of_proposition62 (proposition62_of_scalar_and_graph_bounds h61 h52)

end ScalarPlusNuclear.Proofs
