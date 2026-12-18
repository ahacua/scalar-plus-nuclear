import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

noncomputable section

namespace ScalarPlusNuclear.Proofs

private def toggle {ι : Type} [DecidableEq ι] (i : ι) : (ι → Bool) ≃ (ι → Bool) := by
  let flip (f : ι → Bool) (j : ι) := if j = i then !f j else f j
  have hflip : Function.Involutive flip := by
    intro f
    funext j
    by_cases h : j = i <;> simp [flip, h]
  exact ⟨flip, flip, hflip, hflip⟩

/-- The squared entries across a uniformly chosen cut count each off-diagonal entry
once among the four assignments of signs to its two indices. -/
theorem off_diagonal_le_four_mul_cut_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℝ) {C : ℝ}
    (hC : ∀ f : ι → Bool, (∑ k, ∑ i, if f i = true ∧ f k = false then A k i else 0) ≤ C) :
    (∑ k, ∑ i, if i = k then 0 else A k i) ≤ 4 * C := by
  classical
  let N : ℝ := Fintype.card (ι → Bool)
  let cut (k i : ι) (f : ι → Bool) := if f i = true ∧ f k = false then A k i else 0
  have hentry (k i : ι) :
      4 * (∑ f, cut k i f) = N * (if i = k then 0 else A k i) := by
    by_cases e : i = k
    · subst i
      simp [cut]
    · let a := toggle i
      let b := toggle k
      let F := cut k i
      have h₁ : (∑ f, F (a f)) = ∑ f, F f := a.sum_comp F
      have h₂ : (∑ f, F (b f)) = ∑ f, F f := b.sum_comp F
      have h₃ : (∑ f, F (a (b f))) = ∑ f, F f := (b.trans a).sum_comp F
      have h₄ (f : ι → Bool) : F f + F (a f) + F (b f) + F (a (b f)) = A k i := by
        cases hi : f i <;> cases hk : f k <;>
          simp [F, cut, a, b, toggle, e, Ne.symm e, hi, hk]
      rw [ite_eq_right e]
      change 4 * (∑ f, F f) = _
      calc
        _ = (∑ f, F f) + (∑ f, F (a f)) + (∑ f, F (b f)) + ∑ f, F (a (b f)) := by
          rw [h₁, h₂, h₃]
          ring
        _ = ∑ f : ι → Bool, A k i := by simp_rw [← Finset.sum_add_distrib, h₄]
        _ = N * A k i := by simp [N, nsmul_eq_mul]
  have hcount :
      N * (∑ k, ∑ i, if i = k then 0 else A k i) = 4 * (∑ f, ∑ k, ∑ i, cut k i f) := by
    calc
      _ = ∑ k, ∑ i, N * (if i = k then 0 else A k i) := by simp_rw [Finset.mul_sum]
      _ = ∑ k, ∑ i, 4 * (∑ f, cut k i f) := by simp_rw [hentry]
      _ = 4 * (∑ k, ∑ i, ∑ f, cut k i f) := by simp_rw [Finset.mul_sum]
      _ = 4 * (∑ k, ∑ f, ∑ i, cut k i f) := by
        congr 1
        exact Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
      _ = 4 * (∑ f, ∑ k, ∑ i, cut k i f) := congrArg (4 * ·) Finset.sum_comm
  have hcuts : (∑ f, ∑ k, ∑ i, cut k i f) ≤ N * C := by
    simpa [N, nsmul_eq_mul] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (ι → Bool))) (fun f _ => hC f)
  have hN : 0 < N := by
    change (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ)
    exact_mod_cast Fintype.card_pos (α := ι → Bool)
  apply le_of_mul_le_mul_left ?_ hN
  rw [hcount]
  calc
    _ ≤ 4 * (N * C) := mul_le_mul_of_nonneg_left hcuts (by norm_num)
    _ = N * (4 * C) := by ring

end ScalarPlusNuclear.Proofs
