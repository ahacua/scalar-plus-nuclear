import ScalarPlusNuclear.Families
import Mathlib.Tactic

noncomputable section

namespace ScalarPlusNuclear.Proofs

private def prefixCode (α : Branch) (n : ℕ) : Fin (2 ^ n) :=
  Fin.cast (by simp) (Fintype.equivFin (Fin n → Bool) (fun i => α i))

private theorem prefixCode_eq {α β : Branch} {n : ℕ} :
    prefixCode α n = prefixCode β n ↔ CommonPrefix α β n := by
  constructor
  · intro he i hi
    have h := (Fintype.equivFin (Fin n → Bool)).injective (Fin.cast_injective _ he)
    exact congrFun h ⟨i, hi⟩
  · intro h
    have h' : (fun i : Fin n => α i) = fun i : Fin n => β i := funext fun i => h i i.isLt
    unfold prefixCode
    rw [h']

private def treeOffset : ℕ → ℕ
  | 0 => 0
  | n + 1 => treeOffset n + 2 ^ n * (n * n)

private theorem treeOffset_monotone : Monotone treeOffset :=
  monotone_nat_of_le_succ (fun n => by rw [treeOffset]; exact Nat.le_add_right _ _)

/-- Enumerate quotient slots by level, then by node, then by position at that node. -/
def treeQuotientIndex (α : Branch) (n i k : ℕ) : ℕ :=
  treeOffset n + ((prefixCode α n).val * (n * n) + ((i - 1) * n + k))

private theorem slot_lt {n i k : ℕ} (h : Scheduled n i k) :
    (i - 1) * n + k < n * n := by
  have hi := h.1
  have hin := h.2.1
  have hk := h.2.2
  have hmul := Nat.mul_le_mul_right n (show (i - 1) + 1 ≤ n by omega)
  rw [Nat.add_mul, one_mul] at hmul
  omega

private theorem index_lt_nextLevel (α : Branch) {n i k : ℕ} (hs : Scheduled n i k) :
    treeQuotientIndex α n i k < treeOffset (n + 1) := by
  have hslot := slot_lt hs
  have hnum := (prefixCode α n).isLt
  have hmul := Nat.mul_le_mul_right (n * n) hnum
  change ((prefixCode α n).val + 1) * (n * n) ≤ 2 ^ n * (n * n) at hmul
  rw [Nat.add_mul, one_mul] at hmul
  rw [treeQuotientIndex, treeOffset]
  omega

private theorem index_lt_of_level_lt (α β : Branch) {n i k m p q : ℕ}
    (hs : Scheduled n i k) (hnm : n < m) :
    treeQuotientIndex α n i k < treeQuotientIndex β m p q :=
  (index_lt_nextLevel α hs).trans_le
    ((treeOffset_monotone hnm).trans (Nat.le_add_right _ _))

private theorem unpack (l w s : ℕ) (hs : 0 < s) (hw : w < s) :
    (l * s + w) / s = l ∧ (l * s + w) % s = w := by
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_comm l s, Nat.mul_add_div hs, Nat.div_eq_of_lt hw, Nat.add_zero]
  · simp [Nat.add_mod, Nat.mod_eq_of_lt hw]

theorem treeQuotientIndex_eq_iff (α β : Branch) {n i k m p q : ℕ}
    (h : Scheduled n i k) (h' : Scheduled m p q) :
    treeQuotientIndex α n i k = treeQuotientIndex β m p q ↔
      n = m ∧ i = p ∧ k = q ∧ CommonPrefix α β n := by
  constructor
  · intro he
    have hn : n = m := le_antisymm
      (le_of_not_gt fun hlt => (ne_of_gt (index_lt_of_level_lt β α h' hlt)) he)
      (le_of_not_gt fun hlt => (ne_of_lt (index_lt_of_level_lt α β h hlt)) he)
    subst m
    have hpos : 0 < n := h.1.trans_le h.2.1
    have hp := Nat.mul_pos hpos hpos
    have hi := unpack (prefixCode α n).val ((i - 1) * n + k) (n * n) hp (slot_lt h)
    have hi' := unpack (prefixCode β n).val ((p - 1) * n + q) (n * n) hp (slot_lt h')
    have hcmp := Nat.add_left_cancel he
    have hprefix : prefixCode α n = prefixCode β n := Fin.ext
      (hi.1.symm.trans ((congrArg (· / (n * n)) hcmp).trans hi'.1))
    have hslot := hi.2.symm.trans ((congrArg (· % (n * n)) hcmp).trans hi'.2)
    have hj := unpack (i - 1) k n hpos h.2.2
    have hj' := unpack (p - 1) q n hpos h'.2.2
    have hip := hj.1.symm.trans ((congrArg (· / n) hslot).trans hj'.1)
    have hkq := hj.2.symm.trans ((congrArg (· % n) hslot).trans hj'.2)
    have hi := h.1
    have hpp := h'.1
    exact ⟨rfl, by omega, hkq, prefixCode_eq.mp hprefix⟩
  · rintro ⟨rfl, rfl, rfl, hpre⟩
    simp only [treeQuotientIndex, prefixCode_eq.mpr hpre]

theorem treeQuotientIndex_ordered (α : Branch) {n i k m p q : ℕ}
    (h : Scheduled n i k) (h' : Scheduled m p q)
    (hord : n < m ∨ (n = m ∧ (i < p ∨ (i = p ∧ k < q)))) :
    treeQuotientIndex α n i k < treeQuotientIndex α m p q := by
  rcases hord with hnm | ⟨rfl, hip | ⟨rfl, hkq⟩⟩
  · exact index_lt_of_level_lt α α h hnm
  · have hi := h.1
    have hk := h.2.2
    have hm := Nat.mul_le_mul_right n (show i - 1 + 1 ≤ p - 1 by omega)
    rw [Nat.add_mul, one_mul] at hm
    unfold treeQuotientIndex
    omega
  · unfold treeQuotientIndex
    omega

/-- A prescribed positive dimension for each list position fixes a common request sequence. -/
theorem exists_ACRun_for_tree (h21 : ScalarPlusNuclear.Lemma21)
    (dimEntry : ℕ → ℕ → ℕ) (hentry : ∀ i k, 0 < dimEntry i k) :
    ∃ r : ACRun, ∀ (α : Branch) (n i k : ℕ), Scheduled n i k →
      r.dim (treeQuotientIndex α n i k) = dimEntry i k := by
  classical
  let P := fun j (a : Branch × ℕ × ℕ × ℕ) =>
    Scheduled a.2.1 a.2.2.1 a.2.2.2 ∧
      treeQuotientIndex a.1 a.2.1 a.2.2.1 a.2.2.2 = j
  let d (j : ℕ) : ℕ := if h : ∃ a, P j a then dimEntry h.choose.2.2.1 h.choose.2.2.2 else 1
  have hd (j : ℕ) : 0 < d j := by
    unfold d
    split
    · exact hentry _ _
    · exact Nat.one_pos
  obtain ⟨κ, M, hκ, hM, select, hselect⟩ := h21
  refine ⟨⟨κ, M, hκ, hM, d, hd, fun j => select ((List.range j).map d) (d j), hselect d hd⟩, ?_⟩
  intro α n i k hs
  change d (treeQuotientIndex α n i k) = dimEntry i k
  have h : ∃ a, P (treeQuotientIndex α n i k) a := ⟨(α,n,i,k), hs, rfl⟩
  have he := h.choose_spec
  obtain ⟨_, hi, hk, _⟩ := (treeQuotientIndex_eq_iff _ _ he.1 hs).1 he.2
  simp only [d, dite_eq_left h, hi, hk]

theorem exists_small_quotient_parameter (r : ACRun) :
    ∃ η : ℝ, 0 < η ∧ (1 + r.M) * (2 * η / r.κ) ≤ 1 / 2 := by
  have hM : 0 < 1 + r.M := by linarith [r.M_ge]
  let η := r.κ / (4 * (1 + r.M))
  refine ⟨η, div_pos r.κ_pos (mul_pos (by norm_num) hM), ?_⟩
  have h : (1 + r.M) * (2 * η / r.κ) = 1 / 2 := by
    dsimp [η]
    field_simp [hM.ne', r.κ_pos.ne']
    ring
  exact h.le

end ScalarPlusNuclear.Proofs
