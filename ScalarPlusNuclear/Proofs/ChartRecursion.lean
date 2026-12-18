import ScalarPlusNuclear.Proofs.ChartBirths
import ScalarPlusNuclear.Proofs.FiniteChartPath
import ScalarPlusNuclear.Proofs.QuotientChartStep

noncomputable section

namespace ScalarPlusNuclear.Proofs

open FiniteChartHistory

inductive ChartSlotAt (t : ℕ) where
  | hilbert (n : ℕ) (hn : 0 < n) (ht : hilbertTime n = t)
  | quotient (n i k : ℕ) (hs : Scheduled n i k) (ht : quotientTime n i k = t)

def chartSlotAt (t : ℕ) : ChartSlotAt t := Classical.choice (by
  rcases chartSlot_location t with ⟨n, hn, ht⟩ | ⟨n, i, k, hs, ht⟩
  · exact ⟨.hilbert n hn ht⟩
  · exact ⟨.quotient n i k hs ht⟩)

theorem chartSlotAt_hilbert (n : ℕ) (hn : 0 < n) :
    chartSlotAt (hilbertTime n) = .hilbert n hn rfl := by
  generalize chartSlotAt (hilbertTime n) = s
  cases s with
  | hilbert m hm heq =>
    obtain rfl := hilbertTime_inj_of_pos hm hn heq
    rfl
  | quotient m i k hs heq =>
    exact (hilbertTime_ne_quotientTime hn hs heq.symm).elim

theorem chartSlotAt_quotient {n i k : ℕ} (hs : Scheduled n i k) :
    chartSlotAt (quotientTime n i k) = .quotient n i k hs rfl := by
  generalize chartSlotAt (quotientTime n i k) = s
  cases s with
  | hilbert m hm heq =>
    exact (hilbertTime_ne_quotientTime hm hs heq).elim
  | quotient m p q hq heq =>
    obtain ⟨rfl, rfl, rfl⟩ := quotientTime_inj_of_scheduled hq hs heq
    rfl

def chartMapCast {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A B : Space ℝ} (h : A = B) (J : V →L[ℝ] A.carrier) : V →L[ℝ] B.carrier := by
  cases h
  exact J

@[simp] theorem chartMapCast_norm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A B : Space ℝ} (h : A = B) (J : V →L[ℝ] A.carrier) : ‖chartMapCast h J‖ = ‖J‖ := by
  cases h
  rfl

/-- Data fixed before forming the normed quotients of one branch. -/
structure BranchChartParameters (r : ACRun) (α : Branch) where
  η : ℝ
  η_pos : 0 < η
  small : (1 + r.M) * (2 * η / r.κ) ≤ 1 / 2
  small_quotient : 2 * η / r.κ ≤ 1
  dimensions : ∀ n i k, Scheduled n i k →
    r.dim (treeQuotientIndex α n i k) = stageListDimension i k

def chartZero : Space ℝ := { carrier := Hilb ℝ 0 }

theorem chartZero_eq_zero (x : chartZero.carrier) : x = 0 := by
  apply (WithLp.equiv 2 (Fin 0 → ℝ)).injective
  funext i
  exact Fin.elim0 i

theorem chartZero_finite : FiniteDimensional ℝ chartZero.carrier := by
  change FiniteDimensional ℝ (Hilb ℝ 0)
  infer_instance

structure ChartAppend {t : ℕ} (a : FiniteChartHistory t) where
  next : Space ℝ
  finite : FiniteDimensional ℝ next.carrier
  I : (a.model (Fin.last t)).carrier →ₗᵢ[ℝ] next.carrier

def ChartAppend.history {t : ℕ} {a : FiniteChartHistory t} (s : ChartAppend a) :
    FiniteChartHistory (t + 1) := a.append s.next s.finite s.I

section Quotient

variable {n i k : ℕ} (hs : Scheduled n i k)
  (a : FiniteChartHistory (quotientTime n i k))

def quotientOrigin : Fin (quotientTime n i k + 1) :=
  ⟨hilbertTime i, (hilbertTime_lt_quotientTime_origin hs).trans_le (Nat.le_succ _)⟩

def quotientBirth : Fin (quotientTime n i k + 1) :=
  ⟨hilbertTime i + 1, Nat.succ_lt_succ (hilbertTime_lt_quotientTime_origin hs)⟩

def quotientOriginStep : HilbertChartStep (a.model (quotientOrigin hs)) i :=
  hilbertChartStep (a.model (quotientOrigin hs)) (a.finite (quotientOrigin hs)) hs.1

def quotientOriginMap :=
  a.boundedPath (hilbertTime_lt_quotientTime_origin hs).le le_rfl

def quotientBirthMap (ha : ChartBirths a) :
    Hilb ℝ (2 * i) →L[ℝ] (a.model (Fin.last (quotientTime n i k))).carrier :=
  let birthPath := a.boundedPath (hilbertTime_lt_quotientTime_origin hs) le_rfl
  let hbirth : (quotientOriginStep hs a).next = a.model (quotientBirth hs) :=
    ha i hs.1 (hilbertTime_lt_quotientTime_origin hs)
  birthPath.toContinuousLinearMap.comp (chartMapCast hbirth (quotientOriginStep hs a).J)

def quotientEntry := (quotientOriginStep hs a).entries k

theorem quotientBirthMap_norm (ha : ChartBirths a) : ‖quotientBirthMap hs a ha‖ ≤ 1 := by
  let I := a.boundedPath (hilbertTime_lt_quotientTime_origin hs) le_rfl
  let hb : (quotientOriginStep hs a).next = a.model (quotientBirth hs) :=
    ha i hs.1 (hilbertTime_lt_quotientTime_origin hs)
  exact I.norm_toContinuousLinearMap_comp.trans_le
    ((chartMapCast_norm hb _).trans_le (quotientOriginStep hs a).norm_J)

theorem quotientDimension {r : ACRun} {α : Branch} (p : BranchChartParameters r α) :
    r.dim (treeQuotientIndex α n i k) = (quotientEntry hs a).d :=
  (p.dimensions n i k hs).trans ((quotientOriginStep hs a).dimensions k).symm

def quotientChosenBlock {r : ACRun} {α : Branch} (p : BranchChartParameters r α) :
    ACBlock (quotientEntry hs a).d :=
  cast (congrArg ACBlock (quotientDimension hs a p)) (r.block (treeQuotientIndex α n i k))

private theorem castBlockAdmissible {d e : ℕ} (h : d = e) (b : ACBlock d)
    {κ : ℝ} (hb : b.admissible κ) : (cast (congrArg ACBlock h) b).admissible κ := by
  subst e
  exact hb

def quotientAt {r : ACRun} {α : Branch} (p : BranchChartParameters r α) (ha : ChartBirths a) :
    QuotientChartStep (quotientEntry hs a) (quotientOriginMap hs a)
      (quotientBirthMap hs a ha) p.η (quotientChosenBlock hs a p) :=
  let _ : FiniteDimensional ℝ (a.model ⟨quotientTime n i k, Nat.lt_succ_self _⟩).carrier :=
    a.finite _
  quotientChartStep (quotientEntry hs a) ((quotientOriginStep hs a).lists.1 k)
    (quotientOriginMap hs a) (quotientBirthMap hs a ha) (quotientBirthMap_norm hs a ha)
    (quotientChosenBlock hs a p) r.κ_pos p.η_pos.le p.small_quotient
    (castBlockAdmissible (quotientDimension hs a p) _ (r.valid.1 (treeQuotientIndex α n i k)))

end Quotient

def appendAt {r : ACRun} {α : Branch} (p : BranchChartParameters r α)
    {t : ℕ} (a : FiniteChartHistory t) (ha : ChartBirths a) (s : ChartSlotAt t) :
    {b : ChartAppend a // ChartBirths b.history} := by
  cases s with
  | hilbert n hn ht =>
    let b := hilbertChartStep (a.model (Fin.last t)) (a.finite (Fin.last t)) hn
    refine ⟨⟨b.next, b.finite, b.I⟩, chartBirths_append ha _ _ _ ?_⟩
    intro m hm heq
    obtain rfl := hilbertTime_inj_of_pos hm hn (heq.trans ht.symm)
    rfl
  | quotient n i k hs ht =>
    subst t
    let b := quotientAt hs a p ha
    refine ⟨⟨b.next, b.finite, b.I⟩, chartBirths_append ha _ _ _ ?_⟩
    intro m hm heq
    exact (hilbertTime_ne_quotientTime hm hs heq).elim

/-- The finite construction at a time, with the earlier Hilbert births retained. -/
def branchChartHistory {r : ACRun} {α : Branch} (p : BranchChartParameters r α) :
    ∀ t : ℕ, {a : FiniteChartHistory t // ChartBirths a}
  | 0 => ⟨initial chartZero chartZero_finite, chartBirths_initial chartZero _⟩
  | t + 1 =>
    let previous := branchChartHistory p t
    let step := appendAt p previous.1 previous.2 (chartSlotAt t)
    ⟨step.1.history, step.2⟩

end ScalarPlusNuclear.Proofs
