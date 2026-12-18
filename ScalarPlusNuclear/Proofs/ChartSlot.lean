import ScalarPlusNuclear.Proofs.ChartTimes

namespace ScalarPlusNuclear.Proofs

theorem chartSlot_location (t : ℕ) :
    (∃ n, 0 < n ∧ hilbertTime n = t) ∨
      ∃ n i k, Scheduled n i k ∧ quotientTime n i k = t := by
  rcases constructionChain_location t with ⟨n, hn, ht⟩ | ⟨n, i, k, hs, ht⟩
  · exact Or.inl ⟨n, hn, ht.symm⟩
  · exact Or.inr ⟨n, i, k, hs, ht.symm⟩

private theorem hilbertTime_strictMono_succ : StrictMono (fun n : ℕ => hilbertTime (n + 1)) := by
  apply strictMono_nat_of_lt_succ
  intro a
  change hilbertTime (a + 1) < hilbertTime ((a + 1) + 1)
  rw [hilbertTime_succ_of_pos (n := a + 1) (by omega)]
  exact Nat.lt_add_of_pos_right (by omega)

private theorem hilbertTime_lt_of_pos_of_lt {n m : ℕ} (hn : 0 < n) (h : n < m) :
    hilbertTime n < hilbertTime m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hn.trans h).ne'
  exact hilbertTime_strictMono_succ (show n < m by omega)

private theorem hilbertTime_le_of_pos_of_le {n m : ℕ} (hn : 0 < n) (h : n ≤ m) :
    hilbertTime n ≤ hilbertTime m := by
  rcases lt_or_eq_of_le h with h | rfl
  · exact (hilbertTime_lt_of_pos_of_lt hn h).le
  · exact le_rfl

theorem hilbertTime_inj_of_pos {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (ht : hilbertTime n = hilbertTime m) : n = m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact congrArg Nat.succ (hilbertTime_strictMono_succ.injective ht)

theorem quotientTime_lt_next_hilbertTime {n i k : ℕ} (h : Scheduled n i k) :
    quotientTime n i k < hilbertTime (n + 1) := by
  obtain ⟨hi, hin, hkn⟩ := h
  have hrow := Nat.mul_le_mul_right n (show i - 1 + 1 ≤ n by omega)
  rw [Nat.add_mul, Nat.one_mul] at hrow
  rw [quotientTime, hilbertTime_succ_of_pos (hi.trans_le hin)]
  omega

theorem hilbertTime_ne_quotientTime {n m i k : ℕ} (hn : 0 < n) (hs : Scheduled m i k) :
    hilbertTime n ≠ quotientTime m i k := by
  intro ht
  by_cases h : n ≤ m
  · have hnle := hilbertTime_le_of_pos_of_le hn h
    have hmq : hilbertTime m < quotientTime m i k := by
      unfold quotientTime
      omega
    exact (hnle.trans_lt hmq).ne ht
  · have hmn := hilbertTime_le_of_pos_of_le (Nat.succ_pos m) (show m + 1 ≤ n by omega)
    exact ((quotientTime_lt_next_hilbertTime hs).trans_le hmn).ne ht.symm

theorem quotientTime_inj_of_scheduled {n i k m p q : ℕ}
    (hs : Scheduled n i k) (ht : Scheduled m p q)
    (heq : quotientTime n i k = quotientTime m p q) : n = m ∧ i = p ∧ k = q := by
  have hnm : n = m := by
    rcases lt_trichotomy n m with hnm | hnm | hmn
    · exact ((quotientTime_lt_of_lex hs ht (Or.inl hnm)).ne heq).elim
    · exact hnm
    · exact ((quotientTime_lt_of_lex ht hs (Or.inl hmn)).ne heq.symm).elim
  subst m
  have hip : i = p := by
    rcases lt_trichotomy i p with hip | hip | hpi
    · exact ((quotientTime_lt_of_lex hs ht (Or.inr ⟨rfl, Or.inl hip⟩)).ne heq).elim
    · exact hip
    · exact ((quotientTime_lt_of_lex ht hs (Or.inr ⟨rfl, Or.inl hpi⟩)).ne heq.symm).elim
  subst p
  refine ⟨rfl, rfl, ?_⟩
  unfold quotientTime at heq
  omega

end ScalarPlusNuclear.Proofs
