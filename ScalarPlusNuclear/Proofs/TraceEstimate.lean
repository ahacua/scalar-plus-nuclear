import ScalarPlusNuclear.Proofs.TraceExtension
import ScalarPlusNuclear.Proofs.LiftingSchedule
import ScalarPlusNuclear.Proofs.GraphDistances
import ScalarPlusNuclear.Proofs.ScalarEstimate

noncomputable section

open Filter Topology

namespace ScalarPlusNuclear.Proofs

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {r : ACRun}

private theorem lift_for_trace (h41 : ScalarPlusNuclear.Lemma41) (c : Construction r Y)
    {j n i k d : ℕ} (hs : c.firstFrom j n i k) (hd : r.dim j = d)
    (F : Y →L[ℝ] Hilb ℝ d) (hF : CoordinateBound F)
    (hgraph : j = c.idx n i k →
      (c.entries i k).U.isSome = true ∧ ∀ x, F ((c.entries i k).operator (c.J i) x) = 0) :
    let b := cast (congrArg ACBlock hd) (r.block j)
    ∃ A : Y →L[ℝ] b.V, ‖A‖ ≤ r.B ∧
      ∀ x ∈ c.P n i k, b.adjoint (A x).val = F x := by
  subst d
  let V := c.P n i k
  let F₀ := F.comp V.subtypeL
  have hV : ‖V.subtypeL‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
  obtain ⟨A, hcoord, hA, hkill⟩ :=
    h41 r Y c j n i k hs F₀ (coordinateBound_comp_contraction hF hV)
  have hz (he : j = c.idx n i k) : KillsRange ((c.entries i k).operator (c.J i)) A := by
    apply hkill he.symm (hgraph he).1
    rintro x ⟨h, heq⟩
    change F x.val = 0
    rw [← heq]
    exact (hgraph he).2 h
  obtain ⟨L, hL, heq⟩ := extend_lift_from_firstFrom c hs A hA hz
  exact ⟨L, hL, fun x hx => by rw [heq ⟨x,hx⟩]; exact hcoord ⟨x,hx⟩⟩

omit [CompleteSpace Y] in
private theorem stage_le_prequotient (c : Construction r Y) {j n i k m : ℕ}
    (hs : c.firstFrom j n i k) (hm : 0 < m) (hj : c.idx m 1 0 < j) :
    c.E m ≤ c.P n i k := by
  have hsch : Scheduled m 1 0 := ⟨Nat.one_pos, hm, hm⟩
  have ht := quotientTime_lt_of_index_lt c hsch hs.1 (hj.trans_le hs.2.1)
  have hm' : hilbertTime m < quotientTime m 1 0 := by simp [quotientTime]
  have ht' := hm'.trans ht
  rw [← constructionChain_before_hilbert c hm, ← constructionChain_before_quotient c hs.1]
  exact constructionChain_monotone c ht'.le

omit [CompleteSpace X] in
private theorem trace_along_occurrences (h41 : ScalarPlusNuclear.Lemma41)
    (c : Construction r X) (c' : Construction r Y) (i k : ℕ)
    (T : X →L[ℝ] Y) (F : Y →L[ℝ] Hilb ℝ (c.entries i k).d) (hF : CoordinateBound F)
    (u : ℕ → ℕ) (hu : StrictMono u)
    (hocc : ∀ l, ∃ n, Scheduled n i k ∧ c.idx n i k = u l)
    (hgraph : ∀ (l n' i' k' : ℕ), c'.firstFrom (u l) n' i' k' →
      u l = c'.idx n' i' k' → (c'.entries i' k').U.isSome = true ∧
        ∀ x, F ((c'.entries i' k').operator (c'.J i') x) = 0) :
    TraceBound ((c.entries i k).operator (c.J i)) T F c.K := by
  classical
  choose n hn he using hocc
  have hd (l : ℕ) : r.dim (u l) = (c.entries i k).d := he l ▸ c.agreement (n l) i k (hn l)
  let b := fun l => cast (congrArg ACBlock (hd l)) (r.block (u l))
  have hb (l : ℕ) : (b l).admissible r.κ := by
    have hp {s t : ℕ} (h : s = t) (a : ACBlock s) (ha : a.admissible r.κ) :
        (cast (congrArg ACBlock h) a).admissible r.κ := by subst t; exact ha
    exact hp (hd l) _ (r.valid.1 (u l))
  have hquot (l : ℕ) : QuotientStep c.η (b l) ((c.entries i k).operator (c.J i))
      (c.P (n l) i k) (NextSpace c.E c.P (n l) i k) := by
    have hsource := c.quotient (n l) i k (hn l)
    have hcoh {a a' : ℕ} (h : a = a') {d : ℕ} (e : r.dim a = d) (e' : r.dim a' = d) :
        cast (congrArg ACBlock e) (r.block a) = cast (congrArg ACBlock e') (r.block a') := by
      subst a'
      rfl
    have hEq : cast (congrArg ACBlock (c.agreement (n l) i k (hn l)))
        (r.block (c.idx (n l) i k)) = b l :=
      hcoh (he l) (c.agreement (n l) i k (hn l)) (hd l)
    exact hEq ▸ hsource
  choose n' i' k' hs using fun l => exists_firstFrom c' (u l)
  choose L hL hres using fun l =>
    lift_for_trace h41 c' (hs l) (hd l) F hF (hgraph l _ _ _ (hs l))
  let G (l : ℕ) : Y →L[ℝ] Hilb ℝ (c.entries i k).d :=
    ((LinearMap.toContinuousLinearMap (blockAdjointLinear (b l))).comp (b l).V.subtypeL).comp (L l)
  have hG (l : ℕ) : ‖G l‖ ≤ r.B := by
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg (L l)).trans (hL l))
    intro x
    exact (adjoint_le_supNorm (b l) (hb l) _).trans ((L l).le_of_opNorm_le (hL l) x)
  have hg (y : Y) : Tendsto (fun l => (b l).adjoint (L l y).val) atTop (𝓝 (F y)) := by
    apply tendsto_apply_of_dense_eventual_agreement _ c'.dense G F hG _ y
    rintro x ⟨m, hm, hxm⟩
    have hlate : ∀ᶠ l in atTop, c'.idx m 1 0 < u l :=
      hu.tendsto_atTop.eventually (eventually_gt_atTop _)
    filter_upwards [hlate] with l hl
    exact hres l x (stage_le_prequotient c' (hs l) hm hl hxm)
  exact traceBound_of_block_lifts c.η_pos b hb _ T F _ _ hquot L hL hg

omit [CompleteSpace X] in
private theorem same_position_of_same_index (c : Construction r X) {n i k m p q : ℕ}
    (h : Scheduled n i k) (h' : Scheduled m p q) (he : c.idx n i k = c.idx m p q) :
    n = m ∧ i = p ∧ k = q := by
  have hn : n = m := le_antisymm
    (le_of_not_gt fun hlt => (ne_of_gt (c.ordered _ _ _ _ _ _ h' h (Or.inl hlt))) he)
    (le_of_not_gt fun hlt => (ne_of_lt (c.ordered _ _ _ _ _ _ h h' (Or.inl hlt))) he)
  subst m
  have hi : i = p := le_antisymm
    (le_of_not_gt fun hlt => (ne_of_gt (c.ordered _ _ _ _ _ _ h' h
      (Or.inr ⟨rfl, Or.inl hlt⟩))) he)
    (le_of_not_gt fun hlt => (ne_of_lt (c.ordered _ _ _ _ _ _ h h'
      (Or.inr ⟨rfl, Or.inl hlt⟩))) he)
  subst p
  have hk : k = q := le_antisymm
    (le_of_not_gt fun hlt => (ne_of_gt (c.ordered _ _ _ _ _ _ h' h
      (Or.inr ⟨rfl, Or.inr ⟨rfl, hlt⟩⟩))) he)
    (le_of_not_gt fun hlt => (ne_of_lt (c.ordered _ _ _ _ _ _ h h'
      (Or.inr ⟨rfl, Or.inr ⟨rfl, hlt⟩⟩))) he)
  exact ⟨rfl, rfl, hk⟩

private theorem strictMono_sequence_in_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ n, u n ∈ S := by
  classical
  have h (n : ℕ) : ∃ m ∈ S, n < m := by
    by_contra! hn
    exact hS.not_bddAbove ⟨n, hn⟩
  let u : ℕ → ℕ := Nat.rec (h 0).choose (fun _ n => (h n).choose)
  refine ⟨u, strictMono_nat_of_lt_succ (fun n => (h (u n)).choose_spec.2), ?_⟩
  intro n
  cases n with
  | zero => exact (h 0).choose_spec.1
  | succ n => exact (h (u n)).choose_spec.1

theorem lemma51_of_lemma41 (h41 : ScalarPlusNuclear.Lemma41) : ScalarPlusNuclear.Lemma51 := by
  intro r X _ _ _ c i k hi
  dsimp only
  constructor
  · intro hU T F hF hD
    let n := fun l : ℕ => max i (k + 1) + l
    let u := fun l => c.idx (n l) i k
    have hs (l : ℕ) : Scheduled (n l) i k := by
      unfold Scheduled n
      omega
    have hu : StrictMono u := by
      intro s t hst
      exact c.ordered _ _ _ _ _ _ (hs s) (hs t) (Or.inl (Nat.add_lt_add_left hst _))
    apply trace_along_occurrences h41 c c i k T F hF u hu (fun l => ⟨n l, hs l, rfl⟩)
    intro l n' i' k' hfirst he
    obtain ⟨_, rfl, rfl⟩ := same_position_of_same_index c (hs l) hfirst.1 he
    exact ⟨hU, fun h => congrArg
      (fun G : Hilb ℝ (c.entries i k).d →L[ℝ] Hilb ℝ (c.entries i k).d => G h) hD⟩
  · intro Y _ _ _ c' hiocc T F hF
    obtain ⟨u, hu, hs⟩ := strictMono_sequence_in_infinite hiocc
    apply trace_along_occurrences h41 c c' i k T F hF u hu (fun l => (hs l).2)
    intro l n' i' k' hfirst he
    exact False.elim ((hs l).1 n' i' k' hfirst.1 he.symm)

theorem lemma51 : ScalarPlusNuclear.Lemma51 := lemma51_of_lemma41 lemma41

theorem corollary52 : ScalarPlusNuclear.Corollary52 := corollary52_of_lemma51 lemma51

theorem lemma61 : ScalarPlusNuclear.Lemma61 := lemma61_of_corollary52 corollary52

theorem proposition62 : ScalarPlusNuclear.Proposition62 := proposition62_of_corollary52 corollary52

theorem lemma72 : ScalarPlusNuclear.Lemma72 := lemma72_of_corollary52 corollary52

end ScalarPlusNuclear.Proofs
