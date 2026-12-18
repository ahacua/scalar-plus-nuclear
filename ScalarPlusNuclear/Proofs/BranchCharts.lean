import ScalarPlusNuclear.Proofs.ChartRecursion
import ScalarPlusNuclear.Proofs.ChartTransport
import ScalarPlusNuclear.Proofs.GlobalChartHistory

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {r : ACRun} {α : Branch} (p : BranchChartParameters r α)

def branchAppend (t : ℕ) : ChartAppend (branchChartHistory p t).1 :=
  (appendAt p (branchChartHistory p t).1 (branchChartHistory p t).2 (chartSlotAt t)).1

def branchChartSequence : ChartSequence where
  history t := (branchChartHistory p t).1
  next t := (branchAppend p t).next
  nextFinite t := (branchAppend p t).finite
  inclusion t := (branchAppend p t).I
  extend_eq _ := rfl

private abbrev seq := branchChartSequence p

def branchHilbertStep {n : ℕ} (hn : 0 < n) : HilbertChartStep ((seq p).model (hilbertTime n)) n :=
  hilbertChartStep ((seq p).model (hilbertTime n)) ((seq p).finite (hilbertTime n)) hn

private theorem branchAppend_hilbert {n : ℕ} (hn : 0 < n) :
    branchAppend p (hilbertTime n) = ⟨(branchHilbertStep p hn).next,
      (branchHilbertStep p hn).finite, (branchHilbertStep p hn).I⟩ := by
  unfold branchAppend
  rw [chartSlotAt_hilbert n hn]
  rfl

private theorem branchHilbert_next {n : ℕ} (hn : 0 < n) :
    (branchHilbertStep p hn).next = (seq p).model (hilbertTime n + 1) :=
  (((seq p).model_succ_eq_next (hilbertTime n)).trans
    (congrArg ChartAppend.next (branchAppend_hilbert p hn))).symm

private theorem branchHilbert_first {n : ℕ} (hn : 0 < n) :
    (branchHilbertStep p hn).next = (seq p).model (quotientTime n 1 0) :=
  (branchHilbert_next p hn).trans (congrArg (seq p).model (quotientTime_first n).symm)

def branchEntries (n : ℕ) : ℕ → Entry ((seq p).model (hilbertTime n)).carrier n :=
  if h : 0 < n then (branchHilbertStep p h).entries else fun _ => ⟨1, 0, none⟩

def branchJ (n : ℕ) : Hilb ℝ (2 * n) →L[ℝ] ((seq p).model (quotientTime n 1 0)).carrier :=
  if h : 0 < n then chartMapCast (branchHilbert_first p h) (branchHilbertStep p h).J else 0

theorem chartMapCast_heq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A B : Space ℝ} (h : A = B) (J : V →L[ℝ] A.carrier) : HEq (chartMapCast h J) J := by
  cases h
  rfl

private theorem branchJ_heq {n : ℕ} (hn : 0 < n) :
    HEq ((branchHilbertStep p hn).J) (branchJ p n) := by
  rw [branchJ, dite_eq_left hn]
  exact (chartMapCast_heq _ _).symm

theorem chartSequencePath_congr (s : ChartSequence) {i j k l : ℕ}
    (hsource : i = k) (htarget : j = l) (h : i ≤ j) (h' : k ≤ l) :
    HEq (s.path h) (s.path h') := by
  subst k l
  rfl

private theorem branchHilbert_path {n : ℕ} (hn : 0 < n) :
    HEq (branchHilbertStep p hn).I ((seq p).path (hilbertTime_le_first n)) := by
  have h : HEq ((seq p).inclusion (hilbertTime n)) (branchHilbertStep p hn).I := by
    change HEq (branchAppend p (hilbertTime n)).I _
    rw [branchAppend_hilbert p hn]
    rfl
  have h' := chartSequencePath_congr (seq p) rfl (quotientTime_first n).symm
    (Nat.le_succ (hilbertTime n)) (hilbertTime_le_first n)
  rw [(seq p).path_adjacent] at h'
  exact (h.symm.trans ((seq p).adj_heq_inclusion _).symm).trans h'

private theorem branchHilbertGeometry {n : ℕ} (hn : 0 < n) :
    (∀ x y, ‖(seq p).path (hilbertTime_le_first n) x + branchJ p n y‖ = ‖x‖ + ‖y‖) ∧
      LinearMap.range ((seq p).path (hilbertTime_le_first n)).toLinearMap ⊔
        LinearMap.range (branchJ p n).toLinearMap = ⊤ :=
  chartHilbertSum_transport rfl (branchHilbert_first p hn) (branchHilbert_path p hn)
    (branchJ_heq p hn) (branchHilbertStep p hn).sum (branchHilbertStep p hn).spans

private theorem branchEntries_list {n : ℕ} (hn : 0 < n) : StageList ⊤ (branchEntries p n) := by
  rw [branchEntries, dite_eq_left hn]
  exact (branchHilbertStep p hn).lists

private theorem branchEntry_dim {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (branchEntries p n k).d = stageListDimension n k := by
  rw [branchEntries, dite_eq_left hn]
  exact (branchHilbertStep p hn).dimensions k

private theorem hilbertStep_entry_heq {A B : Space ℝ} (h : A = B)
    (hA : FiniteDimensional ℝ A.carrier) (hB : FiniteDimensional ℝ B.carrier)
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    HEq ((hilbertChartStep A hA hn).entries k) ((hilbertChartStep B hB hn).entries k) := by
  subst B
  rfl

private theorem hilbertStep_J_heq {A B : Space ℝ} (h : A = B)
    (hA : FiniteDimensional ℝ A.carrier) (hB : FiniteDimensional ℝ B.carrier)
    {n : ℕ} (hn : 0 < n) :
    HEq (hilbertChartStep A hA hn).J (hilbertChartStep B hB hn).J := by
  subst B
  rfl

private abbrev quotientHistory (n i k : ℕ) := (branchChartHistory p (quotientTime n i k)).1

private abbrev branchQuotient {n i k : ℕ} (hs : Scheduled n i k) :=
  quotientAt hs (quotientHistory p n i k) p (branchChartHistory p (quotientTime n i k)).2

private theorem branchAppend_quotient {n i k : ℕ} (hs : Scheduled n i k) :
    branchAppend p (quotientTime n i k) = ⟨(branchQuotient p hs).next,
      (branchQuotient p hs).finite, (branchQuotient p hs).I⟩ := by
  unfold branchAppend
  rw [chartSlotAt_quotient hs]
  rfl

private theorem branchQuotient_path {n i k : ℕ} (hs : Scheduled n i k) :
    HEq (branchQuotient p hs).I ((seq p).path (quotientTime_le_nextChart hs)) := by
  have h : HEq ((seq p).inclusion (quotientTime n i k)) (branchQuotient p hs).I := by
    change HEq (branchAppend p (quotientTime n i k)).I _
    rw [branchAppend_quotient p hs]
  have h' := chartSequencePath_congr (seq p) rfl (nextChart_eq_quotientTime_succ hs).symm
    (Nat.le_succ (quotientTime n i k)) (quotientTime_le_nextChart hs)
  rw [(seq p).path_adjacent] at h'
  exact (h.symm.trans ((seq p).adj_heq_inclusion _).symm).trans h'

private theorem branchQuotient_next {n i k : ℕ} (hs : Scheduled n i k) :
    (branchQuotient p hs).next = (seq p).model (nextChart hilbertTime quotientTime n i k) :=
  (congrArg ChartAppend.next (branchAppend_quotient p hs)).symm.trans
    (((seq p).model_succ_eq_next (quotientTime n i k)).symm.trans
      (congrArg (seq p).model (nextChart_eq_quotientTime_succ hs).symm))

private theorem branchQuotient_entry {n i k : ℕ} (hs : Scheduled n i k) :
    HEq (quotientEntry hs (quotientHistory p n i k)) (branchEntries p i k) := by
  rw [branchEntries, dite_eq_left hs.1]
  exact hilbertStep_entry_heq ((seq p).history_model_eq (hilbertTime_lt_quotientTime_origin hs).le)
    _ _ hs.1 k

private theorem branchQuotient_J {n i k : ℕ} (hs : Scheduled n i k) :
    HEq (quotientBirthMap hs (quotientHistory p n i k) (branchChartHistory p (quotientTime n i k)).2)
      (((seq p).path (firstTime_le_quotientTime hs)).toContinuousLinearMap.comp (branchJ p i)) := by
  let h₁ := hilbertTime_lt_quotientTime_origin hs
  have hA := (seq p).history_model_eq h₁
  have hB := congrArg (seq p).model (quotientTime_first i).symm
  have hpath := ((seq p).history_path_heq h₁ le_rfl).trans
    (chartSequencePath_congr (seq p) (quotientTime_first i).symm rfl h₁
      (firstTime_le_quotientTime hs))
  unfold quotientBirthMap
  dsimp only
  exact chartIsometry_comp_continuous_heq (hA.trans hB) rfl hpath
    ((chartMapCast_heq _ _).trans
      ((hilbertStep_J_heq ((seq p).history_model_eq h₁.le) _ _ hs.1).trans
        (branchJ_heq p hs.1)))

private theorem chartPath_comp_next (s : ChartSequence) {i t u : ℕ} (hnext : u = t + 1)
    (hcur : t ≤ u) (hprev : i ≤ t) (hend : i ≤ u) :
    (s.path hcur).comp (s.path hprev) = s.path hend := by
  subst u
  rw [s.path_adjacent]
  exact (s.path_succ hprev).symm

private theorem chartPath_comp_next_map (s : ChartSequence) {i t u : ℕ} (hnext : u = t + 1)
    (hcur : t ≤ u) (hprev : i ≤ t) (hend : i ≤ u) {d : ℕ}
    (J : Hilb ℝ d →L[ℝ] (s.model i).carrier) :
    (s.path hcur).toContinuousLinearMap.comp ((s.path hprev).toContinuousLinearMap.comp J) =
      (s.path hend).toContinuousLinearMap.comp J := by
  ext x
  exact DFunLike.congr_fun (chartPath_comp_next s hnext hcur hprev hend) (J x)

private theorem branchAgreement {n i k : ℕ} (hs : Scheduled n i k) :
    r.dim (treeQuotientIndex α n i k) = (branchEntries p i k).d :=
  (p.dimensions n i k hs).trans (branchEntry_dim p hs.1 k).symm

private theorem branchQuotientGeometry {n i k : ℕ} (hs : Scheduled n i k) :
    QuotientStep p.η (cast (congrArg ACBlock (branchAgreement p hs)) (r.block (treeQuotientIndex α n i k)))
      ((entryMap ((seq p).path (originTime_le_nextChart hs)) (branchEntries p i k)).operator
        (((seq p).path (firstTime_le_nextChart hs)).toContinuousLinearMap.comp (branchJ p i)))
      (LinearMap.range ((seq p).path (quotientTime_le_nextChart hs)).toLinearMap) ⊤ := by
  have hE := (seq p).history_model_eq (hilbertTime_lt_quotientTime_origin hs).le
  have hA := (seq p).history_path_heq (hilbertTime_lt_quotientTime_origin hs).le le_rfl
  have hb := (acBlock_cast_heq (quotientDimension hs (quotientHistory p n i k) p) _).trans
    (acBlock_cast_heq (branchAgreement p hs) (r.block (treeQuotientIndex α n i k))).symm
  have h := chartQuotientStep_transport hE rfl (branchQuotient_next p hs) hA
    (branchQuotient_path p hs) (branchQuotient_J p hs) (branchQuotient_entry p hs) hb
    (branchQuotient p hs).quotient
  erw [chartPath_comp_next (seq p) (nextChart_eq_quotientTime_succ hs)
      (quotientTime_le_nextChart hs) (hilbertTime_lt_quotientTime_origin hs).le (originTime_le_nextChart hs),
    chartPath_comp_next_map (seq p) (nextChart_eq_quotientTime_succ hs)
      (quotientTime_le_nextChart hs) (firstTime_le_quotientTime hs) (firstTime_le_nextChart hs) (branchJ p i)] at h
  exact h

/-- The recursively chosen local charts have the exact data used by the completion. -/
def branchConstructionCharts : ConstructionCharts r (seq p).model (fun _ _ h => (seq p).path h) where
  η := p.η
  η_pos := p.η_pos
  small := p.small
  stage := hilbertTime
  step := quotientTime
  idx := treeQuotientIndex α
  initial := by
    rw [hilbertTime_one]
    exact chartZero_eq_zero
  finiteStage n _ := (seq p).finite (hilbertTime n)
  cofinal := hilbertTime_cofinal
  stage_le_first := hilbertTime_le_first
  step_le_next _ _ _ := quotientTime_le_nextChart
  entry_le_next _ _ _ := originTime_le_nextChart
  hilbert_le_next _ _ _ := firstTime_le_nextChart
  J := branchJ p
  entries := branchEntries p
  hilbertSum _ hn := (branchHilbertGeometry p hn).1
  first _ hn := (branchHilbertGeometry p hn).2
  lists _ hn := branchEntries_list p hn
  ordered _ _ _ _ _ _ := treeQuotientIndex_ordered α
  agreement _ _ _ := branchAgreement p
  quotient _ _ _ := branchQuotientGeometry p

/-- One run with the scheduled dimensions suffices to realize all branches. -/
theorem branchConstructions_of_run (r : ACRun)
    (hdim : ∀ (α : Branch) (n i k : ℕ), Scheduled n i k →
      r.dim (treeQuotientIndex α n i k) = stageListDimension i k) : BranchConstructions := by
  obtain ⟨η, hη, hsmall, hq⟩ := exists_construction_scale r
  let p (α : Branch) : BranchChartParameters r α := ⟨η, hη, hsmall, hq, hdim α⟩
  exact branchConstructions_of_charts r (fun α => (seq (p α)).model)
    (fun α _ _ h => (seq (p α)).path h) (fun α => (seq (p α)).path_directed)
    (fun α => branchConstructionCharts (p α)) (fun _ => rfl)

/-- The adaptive finite-block lemma provides the common scheduled run. -/
theorem branchConstructions_of_lemma21 (h21 : Lemma21) : BranchConstructions := by
  obtain ⟨r, hdim⟩ := exists_ACRun_for_tree h21 stageListDimension stageListDimension_pos
  exact branchConstructions_of_run r hdim

end ScalarPlusNuclear.Proofs
