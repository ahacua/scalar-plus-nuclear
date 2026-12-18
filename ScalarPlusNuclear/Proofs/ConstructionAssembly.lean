import ScalarPlusNuclear.Proofs.ConstructionCompletion
import ScalarPlusNuclear.Proofs.ConstructionTransport
import ScalarPlusNuclear.Proofs.TreeSchedule

noncomputable section

namespace ScalarPlusNuclear.Proofs

def nextChart (stage : ℕ → ℕ) (step : ℕ → ℕ → ℕ → ℕ) (n i k : ℕ) : ℕ :=
  if k + 1 < n then step n i (k + 1)
  else if i < n then step n (i + 1) 0
  else stage (n + 1)

/-- Local data on one branch, before embedding the charts in their common completion. -/
structure ConstructionCharts (r : ACRun) (A : ℕ → Space ℝ)
    (f : ∀ i j, i ≤ j → (A i).carrier →ₗᵢ[ℝ] (A j).carrier) where
  η : ℝ
  η_pos : 0 < η
  small : (1 + r.M) * (2 * η / r.κ) ≤ 1 / 2
  stage : ℕ → ℕ
  step : ℕ → ℕ → ℕ → ℕ
  idx : ℕ → ℕ → ℕ → ℕ
  initial : ∀ x : (A (stage 1)).carrier, x = 0
  finiteStage : ∀ n, 0 < n → FiniteDimensional ℝ (A (stage n)).carrier
  cofinal : ∀ j, ∃ n, 0 < n ∧ j ≤ stage n
  stage_le_first : ∀ n, stage n ≤ step n 1 0
  step_le_next : ∀ n i k, Scheduled n i k → step n i k ≤ nextChart stage step n i k
  entry_le_next : ∀ n i k, Scheduled n i k → stage i ≤ nextChart stage step n i k
  hilbert_le_next : ∀ n i k, Scheduled n i k → step i 1 0 ≤ nextChart stage step n i k
  J : ∀ n, Hilb ℝ (2 * n) →L[ℝ] (A (step n 1 0)).carrier
  entries : ∀ n, ℕ → Entry (A (stage n)).carrier n
  hilbertSum : ∀ n, 0 < n → ∀ x h,
    ‖f (stage n) (step n 1 0) (stage_le_first n) x + J n h‖ = ‖x‖ + ‖h‖
  first : ∀ n, 0 < n →
    LinearMap.range (f (stage n) (step n 1 0) (stage_le_first n)).toLinearMap ⊔
      LinearMap.range (J n).toLinearMap = ⊤
  lists : ∀ n, 0 < n → StageList ⊤ (entries n)
  ordered : ∀ n i k m p q, Scheduled n i k → Scheduled m p q →
    (n < m ∨ (n = m ∧ (i < p ∨ (i = p ∧ k < q)))) → idx n i k < idx m p q
  agreement : ∀ n i k, Scheduled n i k → r.dim (idx n i k) = (entries i k).d
  quotient : ∀ n i k (h : Scheduled n i k),
    QuotientStep η (cast (congrArg ACBlock (agreement n i k h)) (r.block (idx n i k)))
      ((entryMap (f (stage i) (nextChart stage step n i k) (entry_le_next n i k h))
        (entries i k)).operator
        ((f (step i 1 0) (nextChart stage step n i k)
          (hilbert_le_next n i k h)).toContinuousLinearMap.comp (J i)))
      (LinearMap.range (f (step n i k) (nextChart stage step n i k)
        (step_le_next n i k h)).toLinearMap) ⊤

/-- Realize all local quotient and Hilbert sum steps in the completion of a branch. -/
theorem exists_construction_of_charts {r : ACRun} {A : ℕ → Space ℝ}
    {f : ∀ i j, i ≤ j → (A i).carrier →ₗᵢ[ℝ] (A j).carrier}
    [DirectedSystem (fun i => (A i).carrier) (fun i j h => f i j h)]
    (a : ConstructionCharts r A f) :
    ∃ (X : Space ℝ) (c : Construction r X.carrier), c.idx = a.idx := by
  obtain ⟨X, I, hI, hdense⟩ := exists_isometric_completion A f
  let chart (j : ℕ) : Submodule ℝ X.carrier := (⊤ : Submodule ℝ (A j).carrier).map
    (I j).toLinearMap
  let E (n : ℕ) := chart (a.stage n)
  let P (n i k : ℕ) := chart (a.step n i k)
  let J (n : ℕ) := (I (a.step n 1 0)).toContinuousLinearMap.comp (a.J n)
  let entries (n k : ℕ) := entryMap (I (a.stage n)) (a.entries n k)
  have hrange {i j} (h : i ≤ j) :
      (LinearMap.range (f i j h).toLinearMap).map (I j).toLinearMap = chart i := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, Submodule.mem_top, (hI i j h x).symm⟩
    · rintro ⟨x, _, rfl⟩
      exact ⟨f i j h x, ⟨x, rfl⟩, hI i j h x⟩
  have hop {i j t n} (hit : i ≤ t) (hjt : j ≤ t) (e : Entry (A i).carrier n)
      (L : Hilb ℝ (2 * n) →L[ℝ] (A j).carrier) :
      (I t).toContinuousLinearMap.comp
        ((entryMap (f i t hit) e).operator ((f j t hjt).toContinuousLinearMap.comp L)) =
      (entryMap (I i) e).operator ((I j).toContinuousLinearMap.comp L) := by
    obtain ⟨d, D, U⟩ := e
    cases U with
    | none =>
      ext x
      exact hI i t hit (D x)
    | some U =>
      ext x
      change I t (f i t hit (D x) + f j t hjt (L (U x))) = I i (D x) + I j (L (U x))
      rw [map_add, hI, hI]
  have hnext (n i k : ℕ) : chart (nextChart a.stage a.step n i k) = NextSpace E P n i k := by
    unfold nextChart NextSpace E P
    split_ifs <;> rfl
  let c : Construction r X.carrier := {
    η := a.η
    η_pos := a.η_pos
    small := a.small
    E := E
    J := J
    entries := entries
    P := P
    idx := a.idx
    initial := ?_
    finiteStage := ?_
    dense := ?_
    hilbertSum := ?_
    first := ?_
    lists := ?_
    ordered := a.ordered
    agreement := a.agreement
    quotient := ?_ }
  exact ⟨X, c, rfl⟩
  · apply le_antisymm ?_ bot_le
    rintro _ ⟨x, _, rfl⟩
    simp [a.initial x]
  · intro n hn
    let _ := a.finiteStage n hn
    change FiniteDimensional ℝ
      ((⊤ : Submodule ℝ (A (a.stage n)).carrier).map (I _).toLinearMap)
    rw [Submodule.map_top]
    exact LinearMap.finiteDimensional_range _
  · apply hdense.mono
    rintro _ ⟨j, x, rfl⟩
    obtain ⟨n, hn, h⟩ := a.cofinal j
    exact ⟨n, hn, f j (a.stage n) h x, Submodule.mem_top, hI j (a.stage n) h x⟩
  · rintro n hn _ ⟨x, _, rfl⟩ y
    change ‖I (a.stage n) x + I (a.step n 1 0) (a.J n y)‖ = ‖I (a.stage n) x‖ + ‖y‖
    rw [← hI (a.stage n) (a.step n 1 0) (a.stage_le_first n) x, ← map_add]
    simp only [LinearIsometry.norm_map, a.hilbertSum n hn]
  · intro n hn
    change (⊤ : Submodule ℝ (A (a.step n 1 0)).carrier).map (I _).toLinearMap =
      E n ⊔ LinearMap.range (J n).toLinearMap
    rw [← a.first n hn, Submodule.map_sup, hrange]
    congr 1
    exact (LinearMap.range_comp _ _).symm
  · intro n hn
    exact stageList_map (I (a.stage n)) (a.lists n hn)
  · intro n i k h
    have hs := quotientStep_map (I (nextChart a.stage a.step n i k)) (a.quotient n i k h)
    rw [hrange] at hs
    rw [← hnext]
    erw [hop (a.entry_le_next n i k h) (a.hilbert_le_next n i k h) (a.entries i k) (a.J i)] at hs
    exact hs

theorem branchConstructions_of_charts (r : ACRun) (A : Branch → ℕ → Space ℝ)
    (f : ∀ α i j, i ≤ j → (A α i).carrier →ₗᵢ[ℝ] (A α j).carrier)
    (hf : ∀ α, DirectedSystem (fun i => (A α i).carrier) (fun i j h => f α i j h))
    (a : ∀ α, ConstructionCharts r (A α) (f α))
    (ha : ∀ α, (a α).idx = treeQuotientIndex α) : BranchConstructions := by
  have h α := by
    letI := hf α
    exact exists_construction_of_charts (a α)
  choose X c hc using h
  refine ⟨r, X, c, ?_⟩
  intro α β n i k m p q hs ht
  rw [hc α, hc β, ha α, ha β]
  exact treeQuotientIndex_eq_iff α β hs ht

end ScalarPlusNuclear.Proofs
