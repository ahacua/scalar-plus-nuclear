import ScalarPlusNuclear.Proofs.ConstructionAssembly
import ScalarPlusNuclear.Proofs.Schedule

namespace ScalarPlusNuclear.Proofs

theorem hilbertTime_one : hilbertTime 1 = 0 := rfl

theorem hilbertTime_succ_of_pos {n : ℕ} (hn : 0 < n) :
    hilbertTime (n + 1) = hilbertTime n + (1 + n * n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rfl

theorem hilbertTime_cofinal (j : ℕ) : ∃ n, 0 < n ∧ j ≤ hilbertTime n := by
  refine ⟨j + 1, Nat.succ_pos j, ?_⟩
  induction j with
  | zero => omega
  | succ j ih =>
    change j ≤ hilbertTime j.succ at ih
    rw [hilbertTime_succ_of_pos (Nat.succ_pos j)]
    omega

theorem quotientTime_first (n : ℕ) : quotientTime n 1 0 = hilbertTime n + 1 := by
  simp [quotientTime]

theorem hilbertTime_le_first (n : ℕ) : hilbertTime n ≤ quotientTime n 1 0 := by
  rw [quotientTime_first]
  exact Nat.le_succ _

theorem nextChart_eq_quotientTime_succ {n i k : ℕ} (h : Scheduled n i k) :
    nextChart hilbertTime quotientTime n i k = quotientTime n i k + 1 := by
  obtain ⟨hi, hin, hkn⟩ := h
  have hn := hi.trans_le hin
  unfold nextChart
  by_cases hnext : k + 1 < n
  · simp [hnext, quotientTime, Nat.add_assoc]
  · have hk : k + 1 = n := by omega
    have hrow : (i - 1) * n + n = i * n := by
      calc
        _ = (i - 1 + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
        _ = i * n := by rw [Nat.sub_add_cancel hi]
    by_cases hrowNext : i < n
    · simp [hnext, hrowNext, quotientTime]
      omega
    · have hlast : i = n := by omega
      simp [hnext, hrowNext]
      rw [hilbertTime_succ_of_pos hn, quotientTime]
      rw [hlast] at hrow ⊢
      omega

theorem quotientTime_le_nextChart {n i k : ℕ} (h : Scheduled n i k) :
    quotientTime n i k ≤ nextChart hilbertTime quotientTime n i k := by
  rw [nextChart_eq_quotientTime_succ h]
  exact Nat.le_succ _

theorem originTime_le_nextChart {n i k : ℕ} (h : Scheduled n i k) :
    hilbertTime i ≤ nextChart hilbertTime quotientTime n i k :=
  (hilbertTime_lt_quotientTime_origin h).le.trans (quotientTime_le_nextChart h)

theorem firstTime_le_quotientTime {n i k : ℕ} (h : Scheduled n i k) :
    quotientTime i 1 0 ≤ quotientTime n i k := by
  rw [quotientTime_first]
  exact hilbertTime_lt_quotientTime_origin h

theorem firstTime_le_nextChart {n i k : ℕ} (h : Scheduled n i k) :
    quotientTime i 1 0 ≤ nextChart hilbertTime quotientTime n i k :=
  (firstTime_le_quotientTime h).trans (quotientTime_le_nextChart h)

end ScalarPlusNuclear.Proofs
