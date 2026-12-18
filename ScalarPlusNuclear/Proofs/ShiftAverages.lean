import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

noncomputable section

namespace ScalarPlusNuclear.Proofs

/-- A cyclic shift joins each index in the first half with one index in the
second half. Averaging bounds the variance around the overall mean. -/
theorem exists_center_of_shift_bounds {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ)
    {B C : ℝ} (ha : ∀ i, |a i| ≤ B) (hb : ∀ i, |b i| ≤ B)
    (hshift : ∀ s : Fin n, (∑ i, (a i - b (i + s)) ^ 2) ≤ C) :
    ∃ μ : ℝ, |μ| ≤ B ∧ (∑ i, (a i - μ) ^ 2) + (∑ i, (b i - μ) ^ 2) ≤ C := by
  have : NeZero n := ⟨hn.ne'⟩
  let N : ℝ := n
  have hN : 0 < N := by positivity
  let μ : ℝ := ((∑ i, a i) + (∑ i, b i)) / (2 * N)
  have hbound (f : Fin n → ℝ) (hf : ∀ i, |f i| ≤ B) : |∑ i, f i| ≤ N * B := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa [N, nsmul_eq_mul] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => hf i)
  have habs : |μ| ≤ B := by
    dsimp only [μ]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * N), div_le_iff₀ (by positivity)]
    linarith [abs_add_le (∑ i, a i) (∑ i, b i), hbound a ha, hbound b hb]
  let p (i : Fin n) := a i - μ
  let q (i : Fin n) := b i - μ
  have hzero : (∑ i, p i) + (∑ j, q j) = 0 := by
    simp only [p, q, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← show N = (n : ℝ) from rfl]
    have hl : μ * (2 * N) = (∑ i, a i) + (∑ i, b i) := by
      dsimp only [μ]
      exact div_mul_cancel₀ _ (by positivity)
    linarith
  have hrot (i : Fin n) : (∑ s, (a i - b (i + s)) ^ 2) = ∑ j, (a i - b j) ^ 2 :=
    Equiv.sum_comp (Equiv.addLeft i) (fun j => (a i - b j) ^ 2)
  have hadd : (∑ i, ∑ j, (a i - b j) ^ 2) ≤ N * C := by
    calc
      _ = ∑ i, ∑ s, (a i - b (i + s)) ^ 2 := Finset.sum_congr rfl fun i _ => (hrot i).symm
      _ = ∑ s, ∑ i, (a i - b (i + s)) ^ 2 := Finset.sum_comm
      _ ≤ N * C := by
        simpa [N, nsmul_eq_mul] using
          Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun s _ => hshift s)
  have hform :
      (∑ i, ∑ j, (a i - b j) ^ 2) =
        N * ((∑ i, (p i) ^ 2) + ∑ j, (q j) ^ 2) - 2 * (∑ i, p i) * (∑ j, q j) := by
    calc
      _ = ∑ i, ∑ j, ((p i) ^ 2 + (q j) ^ 2 - (2 * p i) * q j) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
        dsimp [p, q]
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hcross :
            (∑ i, ∑ j, (2 * p i) * q j) = (2 * ∑ i, p i) * ∑ j, q j := by
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        rw [hcross, ← Finset.mul_sum]
        dsimp only [N]
        ring
  have hprod : (∑ i, p i) * (∑ j, q j) ≤ 0 := by
    have hh : ∑ i, p i = -(∑ j, q j) := by linarith
    rw [hh, neg_mul]
    exact neg_nonpos.mpr (mul_self_nonneg _)
  exact ⟨μ, habs, le_of_mul_le_mul_left (by linarith [hadd, hform]) hN⟩

end ScalarPlusNuclear.Proofs
