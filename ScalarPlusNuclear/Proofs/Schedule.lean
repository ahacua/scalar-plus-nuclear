import ScalarPlusNuclear.Construction
import Mathlib.Tactic

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ACRun}

-- Stage n+1 occupies one Hilbert addition followed by (n+1)^2 quotient steps.
private def stageStart : ℕ → ℕ
  | 0 => 0
  | n + 1 => stageStart n + (1 + (n + 1) * (n + 1))

private theorem stageStart_lt_succ (n : ℕ) : stageStart n < stageStart (n + 1) := by
  rw [stageStart]
  omega

private theorem stageStart_increasing : StrictMono stageStart :=
  strictMono_nat_of_lt_succ stageStart_lt_succ

private theorem le_stageStart : ∀ n, n ≤ stageStart n
  | 0 => Nat.zero_le _
  | n + 1 => by
    have h₁ := le_stageStart n
    have h₂ := stageStart_lt_succ n
    omega

private theorem exists_stage (t : ℕ) : ∃ n, t < stageStart (n + 1) :=
  ⟨t, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_stageStart _)⟩

private def stageAt (t : ℕ) : ℕ := Nat.find (exists_stage t)

private theorem stageAt_spec (t : ℕ) :
    stageStart (stageAt t) ≤ t ∧ t < stageStart (stageAt t + 1) := by
  refine ⟨?_, Nat.find_spec (exists_stage t)⟩
  cases hn : stageAt t with
  | zero => simp [stageStart]
  | succ n =>
    have h : n < Nat.find (exists_stage t) := by
      change n < stageAt t
      omega
    exact Nat.le_of_not_gt (Nat.find_min (exists_stage t) h)

private theorem stageAt_eq {t n : ℕ} (h₁ : stageStart n ≤ t)
    (h₂ : t < stageStart (n + 1)) : stageAt t = n := by
  obtain ⟨h₃, h₄⟩ := stageAt_spec t
  apply le_antisymm
  · by_contra! h
    exact (not_lt_of_ge (le_trans (stageStart_increasing.monotone (show n + 1 ≤ stageAt t by omega)) h₃)) h₂
  · by_contra! h
    exact (not_lt_of_ge (le_trans (stageStart_increasing.monotone (show stageAt t + 1 ≤ n by omega)) h₁)) h₄

private def slot (c : Construction r X) (n : ℕ) : ℕ → Submodule ℝ X
  | 0 => c.E (n + 1)
  | k + 1 => c.P (n + 1) (k / (n + 1) + 1) (k % (n + 1))

/-- The intervening spaces, including the Hilbert additions, in construction order. -/
def constructionChain (c : Construction r X) (t : ℕ) : Submodule ℝ X :=
  slot c (stageAt t) (t - stageStart (stageAt t))

private theorem constructionChain_offset (c : Construction r X) (n k : ℕ)
    (hk : k ≤ (n + 1) * (n + 1)) :
    constructionChain c (stageStart n + k) = slot c n k := by
  have hn : stageAt (stageStart n + k) = n := by
    apply stageAt_eq (by omega)
    rw [stageStart]
    omega
  simp [constructionChain, hn]

private theorem constructionChain_stage (c : Construction r X) (n : ℕ) :
    constructionChain c (stageStart n) = c.E (n + 1) := by
  simpa [slot] using constructionChain_offset c n 0 (Nat.zero_le _)

private theorem slot_next_quotient (c : Construction r X) (n k : ℕ)
    (h : k < (n + 1) * (n + 1)) :
    let i := k / (n + 1) + 1
    let j := k % (n + 1)
    Scheduled (n + 1) i j ∧
      constructionChain c (stageStart n + (k + 1) + 1) =
        NextSpace c.E c.P (n + 1) i j := by
  let m := n + 1
  have hm : 0 < m := Nat.succ_pos n
  let i := k / m
  let j := k % m
  have hi : i < m := (Nat.div_lt_iff_lt_mul hm).2 h
  have hj : j < m := Nat.mod_lt _ hm
  have hk : m * i + j = k := by
    simpa [i, j, Nat.add_comm] using Nat.mod_add_div k m
  have hmod (a b : ℕ) : (m * a + b) % m = b % m := by
    simp [Nat.add_mod, Nat.mul_mod_right]
  change Scheduled m (i + 1) j ∧
    constructionChain c (stageStart n + (k + 1) + 1) = NextSpace c.E c.P m (i + 1) j
  refine ⟨⟨Nat.succ_pos i, hi, hj⟩, ?_⟩
  by_cases hsmall : j + 1 < m
  · have hlt : k + 1 < m * m := by
      have hb := Nat.mul_le_mul_left m (show i + 1 ≤ m by omega)
      rw [Nat.mul_add, Nat.mul_one] at hb
      omega
    have heq : k + 1 = m * i + (j + 1) := by omega
    have hd : (k + 1) / m = i := by
      rw [heq, Nat.mul_add_div hm, Nat.div_eq_of_lt hsmall, Nat.add_zero]
    have hrem : (k + 1) % m = j + 1 := by
      rw [heq, hmod, Nat.mod_eq_of_lt hsmall]
    rw [Nat.add_assoc, constructionChain_offset c n (k + 1 + 1) hlt, slot]
    change c.P m ((k + 1) / m + 1) ((k + 1) % m) = _
    simp [NextSpace, hsmall, hd, hrem]
  · have heq : k + 1 = m * (i + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    by_cases hi' : i + 1 < m
    · have hlt : k + 1 < m * m := heq ▸ Nat.mul_lt_mul_of_pos_left hi' hm
      rw [Nat.add_assoc, constructionChain_offset c n (k + 1 + 1) hlt, slot]
      change c.P m ((k + 1) / m + 1) ((k + 1) % m) = _
      simp [NextSpace, hsmall, hi', heq, Nat.mul_comm m (i + 1)]
    · have hlast : i + 1 = m := by omega
      have hnext : stageStart n + (k + 1) + 1 = stageStart (n + 1) := by
        rw [stageStart, heq, hlast]
        change stageStart n + (m * m) + 1 = stageStart n + (1 + m * m)
        omega
      rw [hnext, constructionChain_stage]
      simp [NextSpace, hsmall, hi', m]

private theorem cast_admissible {d e : ℕ} (h : d = e) (b : ACBlock d)
    (hb : b.admissible r.κ) : (cast (congrArg ACBlock h) b).admissible r.κ := by
  subst e
  exact hb

theorem constructionChain_step (c : Construction r X) (t : ℕ) :
    (∃ (d : ℕ) (J : Hilb ℝ d →L[ℝ] X),
      constructionChain c (t + 1) = constructionChain c t ⊔ LinearMap.range J.toLinearMap ∧
      ∀ x ∈ constructionChain c t, ∀ h, ‖x + J h‖ = ‖x‖ + ‖h‖) ∨
    ∃ (d : ℕ) (b : ACBlock d) (D : Hilb ℝ d →L[ℝ] X),
      b.admissible r.κ ∧ QuotientStep c.η b D (constructionChain c t)
        (constructionChain c (t + 1)) := by
  obtain ⟨h₁, h₂⟩ := stageAt_spec t
  let n := stageAt t
  change stageStart n ≤ t at h₁
  change t < stageStart (n + 1) at h₂
  rw [stageStart] at h₂
  obtain ⟨k, hEq⟩ := Nat.exists_eq_add_of_le h₁
  rw [hEq] at h₂ ⊢
  have hk : k ≤ (n + 1) * (n + 1) := by omega
  rw [constructionChain_offset c n k hk]
  cases k with
  | zero =>
    left
    refine ⟨2 * (n + 1), c.J (n + 1), ?_, c.hilbertSum (n + 1) (Nat.succ_pos _)⟩
    rw [Nat.add_assoc, constructionChain_offset c n 1 (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]
    simpa [slot] using c.first (n + 1) (Nat.succ_pos _)
  | succ k =>
    right
    have hk' : k < (n + 1) * (n + 1) := hk
    obtain ⟨hs, hnext⟩ := slot_next_quotient c n k hk'
    let i := k / (n + 1) + 1
    let j := k % (n + 1)
    let b := cast (congrArg ACBlock (c.agreement _ i j hs)) (r.block (c.idx _ i j))
    refine ⟨_, b, (c.entries i j).operator (c.J i), ?_, ?_⟩
    · exact cast_admissible (c.agreement (n + 1) i j hs) _ (r.valid.1 (c.idx (n + 1) i j))
    · rw [hnext]
      exact c.quotient _ i j hs

theorem constructionChain_monotone (c : Construction r X) : Monotone (constructionChain c) := by
  apply monotone_nat_of_le_succ
  intro t
  rcases constructionChain_step c t with ⟨_, _, h, _⟩ | ⟨_, _, _, _, _, _, C, h, _⟩
  · rw [h]
    exact le_sup_left
  · rw [h]
    exact le_sup_left

theorem construction_stages_monotone (c : Construction r X) :
    Monotone (fun n : ℕ => c.E (n + 1)) := by
  intro i j hij
  change c.E (i + 1) ≤ c.E (j + 1)
  rw [← constructionChain_stage c i, ← constructionChain_stage c j]
  exact constructionChain_monotone c (stageStart_increasing.monotone hij)

theorem construction_stage_le (c : Construction r X) {i j : ℕ}
    (hi : 0 < i) (hij : i ≤ j) : c.E i ≤ c.E j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show 0 < j by omega).ne'
  exact construction_stages_monotone c (Nat.le_of_succ_le_succ hij)

theorem constructionChain_finite (c : Construction r X) (t : ℕ) :
    FiniteDimensional ℝ (constructionChain c t) := by
  obtain ⟨_, ht⟩ := stageAt_spec t
  have h := constructionChain_monotone c ht.le
  rw [constructionChain_stage] at h
  let _ := c.finiteStage (stageAt t + 1 + 1) (Nat.succ_pos _)
  exact FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

theorem constructionChain_dense (c : Construction r X) :
    Dense (↑(⨆ t, constructionChain c t) : Set X) := by
  apply c.dense.mono
  rintro x ⟨n, hn, hx⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact Submodule.mem_iSup_of_mem (stageStart k) (constructionChain_stage c k ▸ hx)

theorem exists_firstFrom (c : Construction r X) (j : ℕ) :
    ∃ n i k, c.firstFrom j n i k := by
  have hmono : StrictMono (fun n : ℕ => c.idx (n + 1) 1 0) := by
    intro a b hab
    have hs (n : ℕ) : Scheduled (n + 1) 1 0 :=
      ⟨Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _), Nat.succ_pos _⟩
    exact c.ordered _ _ _ _ _ _ (hs a) (hs b) (Or.inl (Nat.succ_lt_succ hab))
  let P := fun t => j ≤ t ∧ ∃ n i k, Scheduled n i k ∧ c.idx n i k = t
  have he : ∃ t, P t :=
    ⟨_, hmono.le_apply, j + 1, 1, 0, ⟨by omega, by omega, by omega⟩, rfl⟩
  classical
  obtain ⟨hj, n, i, k, hs, heq⟩ := Nat.find_spec he
  refine ⟨n, i, k, hs, heq ▸ hj, ?_⟩
  intro m p q hmpq hj'
  rw [heq]
  exact Nat.find_min' he ⟨hj', m, p, q, hmpq, rfl⟩

/-- Time immediately before the Hilbert addition at a positive stage. -/
def hilbertTime (n : ℕ) : ℕ := stageStart (n - 1)

/-- Time immediately before a scheduled quotient. -/
def quotientTime (n i k : ℕ) : ℕ := hilbertTime n + ((i - 1) * n + k + 1)

theorem hilbertTime_lt_quotientTime_origin {n i k : ℕ} (h : Scheduled n i k) :
    hilbertTime i < quotientTime n i k := by
  have hi : hilbertTime i ≤ hilbertTime n :=
    stageStart_increasing.monotone (Nat.sub_le_sub_right h.2.1 1)
  unfold quotientTime
  omega

private theorem quotientSlot_lt {n i k : ℕ} (h : Scheduled n i k) :
    (i - 1) * n + k < n * n := by
  have hi : i - 1 + 1 ≤ n := by
    have h₁ := h.1
    have h₂ := h.2.1
    omega
  have hle := Nat.mul_le_mul_right n hi
  rw [Nat.add_mul, one_mul] at hle
  have hk := h.2.2
  omega

private theorem quotientSlot_div_mod {n i k : ℕ} (h : Scheduled n i k) :
    ((i - 1) * n + k) / n + 1 = i ∧ ((i - 1) * n + k) % n = k := by
  have hn := h.1.trans_le h.2.1
  have hi := h.1
  have hk := h.2.2
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_comm (i - 1) n, Nat.mul_add_div hn, Nat.div_eq_of_lt hk]
    omega
  · simp [Nat.add_mod, Nat.mod_eq_of_lt hk]

theorem constructionChain_before_hilbert (c : Construction r X) {n : ℕ} (hn : 0 < n) :
    constructionChain c (hilbertTime n) = c.E n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact constructionChain_stage c n

theorem constructionChain_after_hilbert (c : Construction r X) {n : ℕ} (hn : 0 < n) :
    constructionChain c (hilbertTime n + 1) = c.P n 1 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change constructionChain c (stageStart n + 1) = _
  rw [constructionChain_offset c n 1 (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]
  simp [slot]

theorem constructionChain_before_quotient (c : Construction r X) {n i k : ℕ}
    (h : Scheduled n i k) :
    constructionChain c (quotientTime n i k) = c.P n i k := by
  have hn := h.1.trans_le h.2.1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hv := quotientSlot_lt h
  change constructionChain c (stageStart n + ((i - 1) * (n + 1) + k + 1)) = _
  rw [constructionChain_offset c n _ hv, slot]
  obtain ⟨hd, hm⟩ := quotientSlot_div_mod h
  rw [hd, hm]

theorem constructionChain_after_quotient (c : Construction r X) {n i k : ℕ}
    (h : Scheduled n i k) :
    constructionChain c (quotientTime n i k + 1) = NextSpace c.E c.P n i k := by
  have hn := h.1.trans_le h.2.1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hv := quotientSlot_lt h
  change constructionChain c (stageStart n + ((i - 1) * (n + 1) + k + 1) + 1) = _
  obtain ⟨_, hnext⟩ := slot_next_quotient c n _ hv
  obtain ⟨hd, hm⟩ := quotientSlot_div_mod h
  rwa [hd, hm] at hnext

theorem constructionChain_location (t : ℕ) :
    (∃ n, 0 < n ∧ t = hilbertTime n) ∨
      ∃ n i k, Scheduled n i k ∧ t = quotientTime n i k := by
  let n := stageAt t
  obtain ⟨hl, hh⟩ := stageAt_spec t
  change stageStart n ≤ t at hl
  change t < stageStart (n + 1) at hh
  rw [stageStart] at hh
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hl
  rw [hs] at hh
  cases s with
  | zero => exact Or.inl ⟨n + 1, Nat.succ_pos _, by simpa [hilbertTime] using hs⟩
  | succ s =>
    right
    let i := s / (n + 1) + 1
    let k := s % (n + 1)
    have hlt : s < (n + 1) * (n + 1) := by omega
    have hi : i ≤ n + 1 := (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).2 hlt
    have hk : k < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
    refine ⟨n + 1, i, k, ⟨Nat.succ_pos _, hi, hk⟩, ?_⟩
    have h : (s / (n + 1)) * (n + 1) + s % (n + 1) = s := by
      calc
        _ = s % (n + 1) + (n + 1) * (s / (n + 1)) := by ac_rfl
        _ = s := Nat.mod_add_div s (n + 1)
    simpa only [quotientTime, hilbertTime, Nat.add_sub_cancel, i, k, h] using hs

private theorem quotientTime_lt_nextStage {n i k : ℕ} (h : Scheduled n i k) :
    quotientTime n i k < stageStart n := by
  have hn : 0 < n := h.1.trans_le h.2.1
  have hv := quotientSlot_lt h
  cases n with
  | zero => omega
  | succ n =>
    change stageStart n + ((i - 1) * (n + 1) + k + 1) < stageStart (n + 1)
    rw [stageStart]
    omega

theorem quotientTime_lt_of_lex {n i k m p q : ℕ} (h : Scheduled n i k)
    (h' : Scheduled m p q) (hlex : n < m ∨ (n = m ∧ (i < p ∨ (i = p ∧ k < q)))) :
    quotientTime n i k < quotientTime m p q := by
  rcases hlex with hnm | ⟨rfl, hip | ⟨rfl, hkq⟩⟩
  · exact (quotientTime_lt_nextStage h).trans_le
      ((stageStart_increasing.monotone (show n ≤ m - 1 by omega)).trans (Nat.le_add_right _ _))
  · have hpos := h.1
    have hstep := Nat.mul_le_mul_right n (show i - 1 + 1 ≤ p - 1 by omega)
    have hk := h.2.2
    rw [Nat.add_mul, one_mul] at hstep
    unfold quotientTime
    omega
  · unfold quotientTime
    omega

theorem quotientTime_lex_of_lt {n i k m p q : ℕ} (h : Scheduled n i k)
    (h' : Scheduled m p q) (ht : quotientTime n i k < quotientTime m p q) :
    n < m ∨ (n = m ∧ (i < p ∨ (i = p ∧ k < q))) := by
  by_contra! hlex
  obtain hnm | rfl := lt_or_eq_of_le hlex.1
  · exact (asymm ht) (quotientTime_lt_of_lex h' h (Or.inl hnm))
  have hpi : p ≤ i := (hlex.2 rfl).1
  obtain hpi | rfl := lt_or_eq_of_le hpi
  · exact (asymm ht) (quotientTime_lt_of_lex h' h (Or.inr ⟨rfl, Or.inl hpi⟩))
  have hqk : q ≤ k := (hlex.2 rfl).2 rfl
  obtain hqk | rfl := lt_or_eq_of_le hqk
  · exact (asymm ht) (quotientTime_lt_of_lex h' h (Or.inr ⟨rfl, Or.inr ⟨rfl, hqk⟩⟩))
  exact lt_irrefl _ ht

theorem quotientIndex_lt_of_time_lt (c : Construction r X) {n i k m p q : ℕ}
    (h : Scheduled n i k) (h' : Scheduled m p q)
    (ht : quotientTime n i k < quotientTime m p q) :
    c.idx n i k < c.idx m p q :=
  c.ordered n i k m p q h h' (quotientTime_lex_of_lt h h' ht)

theorem quotientTime_lt_of_index_lt (c : Construction r X) {n i k m p q : ℕ}
    (h : Scheduled n i k) (h' : Scheduled m p q)
    (hidx : c.idx n i k < c.idx m p q) :
    quotientTime n i k < quotientTime m p q := by
  apply quotientTime_lt_of_lex h h'
  by_contra! hlex
  obtain hnm | rfl := lt_or_eq_of_le hlex.1
  · exact (asymm hidx) (c.ordered _ _ _ _ _ _ h' h (Or.inl hnm))
  obtain hpi | rfl := lt_or_eq_of_le (hlex.2 rfl).1
  · exact (asymm hidx) (c.ordered _ _ _ _ _ _ h' h (Or.inr ⟨rfl, Or.inl hpi⟩))
  obtain hqk | rfl := lt_or_eq_of_le ((hlex.2 rfl).2 rfl)
  · exact (asymm hidx) (c.ordered _ _ _ _ _ _ h' h (Or.inr ⟨rfl, Or.inr ⟨rfl, hqk⟩⟩))
  exact lt_irrefl _ hidx

theorem quotientIndex_lt_before_firstFrom (c : Construction r X) {j n i k m p q : ℕ}
    (h : c.firstFrom j n i k) (h' : Scheduled m p q)
    (ht : quotientTime m p q < quotientTime n i k) : c.idx m p q < j := by
  by_contra! hj
  exact (not_le_of_gt (quotientIndex_lt_of_time_lt c h' h.1 ht)) (h.2.2 m p q h' hj)

end ScalarPlusNuclear.Proofs
