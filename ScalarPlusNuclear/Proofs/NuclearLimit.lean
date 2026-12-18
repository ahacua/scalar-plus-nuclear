import ScalarPlusNuclear.Proofs.Nuclear
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section

open Filter Topology

namespace ScalarPlusNuclear.Proofs

variable {𝕜 E F : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem isNuclear_of_nuclearBound {T : E →L[𝕜] F} {C : ℝ} (h : NuclearBound T C) :
    IsNuclear T := by
  obtain ⟨f, y, hrep, _⟩ := h.2 1 zero_lt_one
  exact ⟨f, y, hrep⟩

theorem nuclearBound_mono {T : E →L[𝕜] F} {C D : ℝ} (h : NuclearBound T C)
    (hCD : C ≤ D) : NuclearBound T D := by
  refine ⟨h.1.trans hCD, fun ε hε => ?_⟩
  obtain ⟨f, y, hrep, hcost⟩ := h.2 ε hε
  exact ⟨f, y, hrep, hcost.trans_le (add_le_add hCD le_rfl)⟩

theorem opNorm_le_of_nuclearBound {T : E →L[𝕜] F} {C : ℝ} (h : NuclearBound T C) :
    ‖T‖ ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, y, hrep, hcost⟩ := h.2 ε hε
  apply le_trans _ hcost.le
  exact hrep.2.norm_le_of_bounded hrep.1.hasSum (fun i => by
    rw [ContinuousLinearMap.norm_smulRight_apply])

variable [CompleteSpace F]

set_option maxHeartbeats 1000000 in
/-- A convergent sum of nuclear operators with summable bounds has a nuclear
representation obtained by flattening the component rank-one series. -/
theorem nuclearBound_of_hasSum {T : E →L[𝕜] F} {U : ℕ → E →L[𝕜] F} {c : ℕ → ℝ}
    (hU : HasSum U T) (hc : Summable c) (hbound : ∀ n, NuclearBound (U n) (c n)) :
    NuclearBound T (∑' n, c n) := by
  refine ⟨tsum_nonneg (fun n => (hbound n).1), fun ε hε => ?_⟩
  let δ (n : ℕ) := ε / 4 * (1 / 2 : ℝ) ^ n
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδsum : Summable δ :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).mul_left _
  have hδtsum : ∑' n, δ n = ε / 2 := by
    rw [show δ = (fun n : ℕ => ε / 4 * (1 / 2 : ℝ) ^ n) from rfl,
      tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  choose f y hrep hcost using fun n => (hbound n).2 (δ n) (hδ n)
  let cost (p : ℕ × ℕ) := ‖f p.1 p.2‖ * ‖y p.1 p.2‖
  let term (p : ℕ × ℕ) := (f p.1 p.2).smulRight (y p.1 p.2)
  have hcost₀ : 0 ≤ cost := fun _ => by dsimp [cost]; positivity
  have hrows (n : ℕ) : Summable (fun j => cost (n, j)) := (hrep n).1
  have hseries : Summable (fun n => ∑' j, cost (n, j)) :=
    Summable.of_nonneg_of_le (fun n => tsum_nonneg fun j => hcost₀ (n, j))
      (fun n => (hcost n).le) (hc.add hδsum)
  have hcostsum : Summable cost := (summable_prod_of_nonneg hcost₀).2 ⟨hrows, hseries⟩
  have hterm : Summable term := Summable.of_norm_bounded hcostsum (fun p => by
    change ‖(f p.1 p.2).smulRight (y p.1 p.2)‖ ≤ ‖f p.1 p.2‖ * ‖y p.1 p.2‖
    rw [ContinuousLinearMap.norm_smulRight_apply])
  have htermsum : HasSum term T := by
    have h := hterm.hasSum.prod_fiberwise (fun n => (hrep n).2)
    exact h.unique hU ▸ hterm.hasSum
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  refine ⟨fun n => f (e n).1 (e n).2, fun n => y (e n).1 (e n).2,
    ⟨(e.summable_iff.mpr hcostsum), e.hasSum_iff.mpr htermsum⟩, ?_⟩
  change (∑' n, cost (e n)) < _
  rw [e.tsum_eq cost, hcostsum.tsum_prod]
  apply lt_of_le_of_lt (hseries.tsum_le_tsum (fun n => (hcost n).le) (hc.add hδsum))
  rw [hc.tsum_add hδsum, hδtsum]
  linarith

/-- A sequence with uniform nuclear bounds and arbitrarily small nuclear tail
differences retains the same nuclear bound at its operator-norm limit. -/
theorem nuclearBound_of_tendsto_of_ordered_cauchy
    {S : ℕ → E →L[𝕜] F} {T : E →L[𝕜] F} {C : ℝ}
    (hlim : Tendsto S atTop (𝓝 T)) (hbase : ∀ n, NuclearBound (S n) C)
    (hCauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n m : ℕ, N ≤ m → m ≤ n →
      NuclearBound (S n - S m) ε) :
    NuclearBound T C := by
  refine ⟨(hbase 0).1, fun ε hε => ?_⟩
  let δ (n : ℕ) := ε / 8 * (1 / 2 : ℝ) ^ n
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδsum : Summable δ :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).mul_left _
  have hδtsum : ∑' n, δ n = ε / 4 := by
    rw [show δ = (fun n : ℕ => ε / 8 * (1 / 2 : ℝ) ^ n) from rfl,
      tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  choose N hN using fun n => hCauchy (δ n) (hδ n)
  let q : ℕ → ℕ := Nat.rec (N 0) (fun n m => max (m + 1) (N (n + 1)))
  have hqN (n : ℕ) : N n ≤ q n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have hq : StrictMono q := strictMono_nat_of_lt_succ fun n => Nat.lt_succ_self _ |>.trans_le
    (show q n + 1 ≤ q (n + 1) from le_max_left _ _)
  let U : ℕ → E →L[𝕜] F
    | 0 => S (q 0)
    | n + 1 => S (q (n + 1)) - S (q n)
  let b : ℕ → ℝ
    | 0 => C
    | n + 1 => δ n
  have hb : ∀ n, NuclearBound (U n) (b n)
    | 0 => hbase (q 0)
    | n + 1 => hN n _ _ (hqN n) (hq.monotone (Nat.le_succ n))
  have hbs : Summable b := (summable_nat_add_iff 1).1 hδsum
  have hUs : Summable U :=
    Summable.of_norm_bounded hbs (fun n => opNorm_le_of_nuclearBound (hb n))
  have htel (n : ℕ) : ∑ j ∈ Finset.range (n + 1), U j = S (q n) := by
    induction n with
    | zero => simp [U]
    | succ n hn => rw [Finset.sum_range_succ, hn]; change S (q n) + (S (q (n + 1)) - S (q n)) = _
                   abel
  have htends := hUs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun n => ∑ j ∈ Finset.range (n + 1), U j) atTop (𝓝 (∑' n, U n)) at htends
  simp_rw [htel] at htends
  have htEq : (∑' n, U n) = T :=
    tendsto_nhds_unique htends (hlim.comp hq.tendsto_atTop)
  have hsumU : HasSum U T := htEq ▸ hUs.hasSum
  have hsumB : (∑' n, b n) = C + ε / 4 := by
    rw [hbs.tsum_eq_zero_add]
    exact congrArg (C + ·) hδtsum
  obtain ⟨f, y, hrep, hcost⟩ := (nuclearBound_of_hasSum hsumU hbs hb).2 (ε / 2) (by positivity)
  exact ⟨f, y, hrep, by rw [hsumB] at hcost; linarith⟩

/-- The nuclear-bound limit lemma for a symmetric Cauchy hypothesis. -/
theorem nuclearBound_of_tendsto_of_cauchy
    {S : ℕ → E →L[𝕜] F} {T : E →L[𝕜] F} {C : ℝ}
    (hlim : Tendsto S atTop (𝓝 T)) (hbase : ∀ n, NuclearBound (S n) C)
    (hCauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
      NuclearBound (S n - S m) ε) :
    NuclearBound T C :=
  nuclearBound_of_tendsto_of_ordered_cauchy hlim hbase fun ε hε => by
    obtain ⟨N, hN⟩ := hCauchy ε hε
    exact ⟨N, fun n m hm hmn => hN n m (hm.trans hmn) hm⟩

end ScalarPlusNuclear.Proofs
