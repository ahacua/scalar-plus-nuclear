import ScalarPlusNuclear.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

noncomputable section

open scoped BigOperators

namespace ScalarPlusNuclear.Proofs

private def realSign (e : Bool) : ℝ := if e then 1 else -1

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private def signedSum {d : ℕ} (x : Fin d → X) (e : Fin d → Bool) : X :=
  ∑ i, realSign (e i) • x i

/-- The Rademacher mean with the uniform probability on the sign vectors. -/
def rademacherMean {d : ℕ} (x : Fin d → X) : ℝ :=
  𝔼 e : Fin d → Bool, ‖signedSum x e‖

theorem rademacherMean_eq_sign_average {d : ℕ} (x : Fin d → X) :
    rademacherMean x = (∑ e : Fin d → Bool, ‖∑ i, (if e i then (1 : ℝ) else -1) • x i‖) /
      (2 : ℝ) ^ d := by
  rw [rademacherMean, Fintype.expect_eq_sum_div_card]
  simp [signedSum, realSign]

def colorSums {d k : ℕ} (x : Fin d → X) (c : Fin d → Fin k)
    (e : Fin d → Bool) (j : Fin k) : X :=
  ∑ i, if c i = j then realSign (e i) • x i else 0

private def randomizedSigns {d k : ℕ} (c : Fin d → Fin k) (δ : Fin k → Bool) :
    (Fin d → Bool) ≃ (Fin d → Bool) := by
  let f (e : Fin d → Bool) (i : Fin d) := if δ (c i) then e i else !e i
  have hf : Function.Involutive f := by
    intro e
    funext i
    cases hc : δ (c i) <;> simp [f, hc]
  exact ⟨f, f, hf, hf⟩

private theorem signed_colorSums {d k : ℕ} (x : Fin d → X) (c : Fin d → Fin k)
    (e : Fin d → Bool) (δ : Fin k → Bool) :
    signedSum (colorSums x c e) δ = signedSum x (randomizedSigns c δ e) := by
  classical
  simp only [signedSum, colorSums, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_ite, smul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), smul_smul]
  change (realSign (δ (c i)) * realSign (e i)) • x i =
    realSign (if δ (c i) then e i else !(e i)) • x i
  cases δ (c i) <;> cases e i <;> simp [realSign]

private theorem expect_signed_colorSums {d k : ℕ} (x : Fin d → X) (c : Fin d → Fin k) :
    (𝔼 e : Fin d → Bool, 𝔼 δ : Fin k → Bool, ‖signedSum (colorSums x c e) δ‖) =
      rademacherMean x := by
  rw [Finset.expect_comm]
  have hmap (δ : Fin k → Bool) :
      (𝔼 e : Fin d → Bool, ‖signedSum (colorSums x c e) δ‖) = rademacherMean x :=
    Fintype.expect_equiv (randomizedSigns c δ) _ _ (fun e => congrArg norm (signed_colorSums x c e δ))
  simp only [hmap, Fintype.expect_const]

private theorem sum_le_sqrt_card_mul_sqrt_sq {k : ℕ} (f : Fin k → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    ∑ i, f i ≤ Real.sqrt k * Real.sqrt (∑ i, f i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin k => (1 : ℝ)) f
  apply (sq_le_sq₀ (Finset.sum_nonneg (fun i _ => hf i)) (by positivity)).1
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simpa using h

private theorem sum_le_fourthRootFactor {k : ℕ} (f : Fin k → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i, f i ≤ Real.sqrt k * Real.sqrt (Real.sqrt k) *
      Real.sqrt (Real.sqrt (∑ i, f i ^ 4)) := by
  have h₁ := sum_le_sqrt_card_mul_sqrt_sq f hf
  have h₂ := sum_le_sqrt_card_mul_sqrt_sq (fun i => f i ^ 2) (fun i => sq_nonneg _)
  simp only [← pow_mul] at h₂
  have h := Real.sqrt_le_sqrt h₂
  rw [Real.sqrt_mul (Real.sqrt_nonneg _)] at h
  exact h₁.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))

/-- Under the fourth-power Rademacher cotype estimate, random assignment to
one of (k) color classes lowers the Rademacher mean of a fixed class by
a factor of (k^{-1/4}). -/
theorem rademacherMean_fixed_color_le {C : ℝ}
    (hC : ∀ (m : ℕ) (y : Fin m → X),
      Real.sqrt (Real.sqrt (∑ j, ‖y j‖ ^ 4)) ≤ C * rademacherMean y)
    {d k : ℕ} (x : Fin d → X) (j₀ : Fin k) :
    Real.sqrt (Real.sqrt k) * (𝔼 c : Fin d → Fin k, 𝔼 e : Fin d → Bool, ‖colorSums x c e j₀‖) ≤
      C * rademacherMean x := by
  classical
  let A := 𝔼 c : Fin d → Fin k, 𝔼 e : Fin d → Bool, ‖colorSums x c e j₀‖
  let Q := Real.sqrt (Real.sqrt k)
  have hQ : 0 < Q := by
    have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) j₀.isLt
    dsimp [Q]
    positivity
  let : Nonempty (Fin d → Fin k) := ⟨fun _ => j₀⟩
  have hconst (j : Fin k) :
      (𝔼 c : Fin d → Fin k, 𝔼 e : Fin d → Bool, ‖colorSums x c e j‖) = A := by
    let p := Equiv.swap j j₀
    let e := Equiv.piCongrRight (fun _ : Fin d => p)
    have hc (c : Fin d → Fin k) (s : Fin d → Bool) :
        colorSums x (e c) s j₀ = colorSums x c s j := by
      unfold colorSums
      refine Finset.sum_congr rfl fun i _ => ?_
      have hh : ((e c) i = j₀) ↔ c i = j := by
        change (p (c i) = j₀) ↔ _
        rw [← Equiv.swap_apply_left j j₀]
        exact p.injective.eq_iff
      rw [if_congr hh rfl rfl]
    calc
      _ = 𝔼 c : Fin d → Fin k, 𝔼 s : Fin d → Bool, ‖colorSums x (e c) s j₀‖ := by simp_rw [hc]
      _ = A := Fintype.expect_equiv e _ _ (fun _ => rfl)
  have havg :
      (𝔼 c : Fin d → Fin k, 𝔼 e : Fin d → Bool, ∑ j, ‖colorSums x c e j‖) ≤
        (Real.sqrt k * Q) * (C * rademacherMean x) := by
    calc
      _ ≤ 𝔼 c : Fin d → Fin k, 𝔼 e : Fin d → Bool,
          (Real.sqrt k * Q) * (C * rademacherMean (colorSums x c e)) := by
        apply Finset.expect_le_expect
        intro c _
        apply Finset.expect_le_expect
        intro e _
        have h := sum_le_fourthRootFactor (fun j => ‖colorSums x c e j‖) (fun _ => norm_nonneg _)
        exact h.trans (mul_le_mul_of_nonneg_left (hC k (colorSums x c e)) (by positivity))
      _ = _ := by
        simp_rw [← Finset.mul_expect]
        simp only [rademacherMean, expect_signed_colorSums, Fintype.expect_const]
  have heq : (𝔼 c : Fin d → Fin k, 𝔼 e : Fin d → Bool, ∑ j, ‖colorSums x c e j‖) = k * A := by
    simp_rw [Finset.expect_sum_comm, hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hQ₂ : Q ^ 2 = Real.sqrt k := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hQ₄ : Q ^ 4 = (k : ℝ) := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hQ₂, Real.sq_sqrt (by positivity)]
  rw [heq, ← hQ₂, ← hQ₄] at havg
  apply le_of_mul_le_mul_left ?_ (pow_pos hQ 3)
  convert havg using 1 <;> ring

private theorem rademacherMean_add_smul_le {d : ℕ} (x y : Fin d → X) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rademacherMean (fun i => a • x i + b • y i) ≤
      a * rademacherMean x + b * rademacherMean y := by
  have hs (e : Fin d → Bool) :
      signedSum (fun i => a • x i + b • y i) e = a • signedSum x e + b • signedSum y e := by
    simp only [signedSum, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
    congr 1 <;> exact Finset.sum_congr rfl (fun i _ => by rw [mul_comm])
  unfold rademacherMean
  rw [Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect (fun e _ => ?_)
  simpa only [hs, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using
    norm_add_le (a • signedSum x e) (b • signedSum y e)

private theorem rademacherMean_signflip {d : ℕ} (x : Fin d → X) (i : Fin d) :
    rademacherMean (Function.update x i (-x i)) = rademacherMean x := by
  classical
  let δ (j : Fin d) := decide (j ≠ i)
  let π := randomizedSigns (id : Fin d → Fin d) δ
  unfold rademacherMean
  refine Fintype.expect_equiv π _ _ (fun e => congrArg norm ?_)
  unfold signedSum
  refine Finset.sum_congr rfl (fun j _ => ?_)
  change realSign (e j) • Function.update x i (-x i) j =
    realSign (if δ j then e j else !e j) • x j
  by_cases h : j = i
  · subst j
    cases e i <;> simp [Function.update, δ, realSign]
  · simp [δ, h]

theorem rademacherMean_add_le {d : ℕ} (x y : Fin d → X) :
    rademacherMean (fun i => x i + y i) ≤ rademacherMean x + rademacherMean y := by
  simpa only [one_smul, one_mul] using rademacherMean_add_smul_le x y 1 1 zero_le_one zero_le_one

private theorem rademacherMean_update_le {d : ℕ} (x : Fin d → X) (i : Fin d)
    (t : ℝ) (ht : |t| ≤ 1) :
    rademacherMean (Function.update x i (t • x i)) ≤ rademacherMean x := by
  let a := (1 + t) / 2
  let b := (1 - t) / 2
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hab : a + b = 1 := by dsimp [a, b]; ring
  have hs : Function.update x i (t • x i) =
      fun j => a • x j + b • Function.update x i (-x i) j := by
    funext j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self, Function.update_self, smul_neg, ← sub_eq_add_neg, ← sub_smul]
      congr 1
      dsimp [a, b]
      ring
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, ← add_smul, hab, one_smul]
  rw [hs]
  have h := rademacherMean_add_smul_le x (Function.update x i (-x i)) a b ha hb
  rwa [rademacherMean_signflip, ← add_mul, hab, one_mul] at h

/-- Contraction of a finite collection of coefficients does not increase
the uniform Rademacher mean. -/
theorem rademacherMean_contraction {d : ℕ} (x : Fin d → X) (t : Fin d → ℝ)
    (ht : ∀ i, |t i| ≤ 1) :
    rademacherMean (fun i => t i • x i) ≤ rademacherMean x := by
  classical
  have hsubset (s : Finset (Fin d)) :
      rademacherMean (fun i => if i ∈ s then t i • x i else x i) ≤ rademacherMean x := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
        let y (j : Fin d) := if j ∈ s then t j • x j else x j
        have heq : (fun j => if j ∈ insert i s then t j • x j else x j) =
            Function.update y i (t i • y i) := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [y, hi]
          · simp [y, hj]
        rw [heq]
        exact (rademacherMean_update_le y i (t i) (ht i)).trans ih
  simpa using hsubset Finset.univ

/-- A common bound on real coefficients scales the finite Rademacher mean. -/
theorem rademacherMean_bounded_multipliers {d : ℕ} (x : Fin d → X) (t : Fin d → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (ht : ∀ i, |t i| ≤ B) :
    rademacherMean (fun i => t i • x i) ≤ B * rademacherMean x := by
  by_cases hzero : B = 0
  · subst B
    have ht' (i : Fin d) : t i = 0 := abs_nonpos_iff.mp (ht i)
    simp [ht', rademacherMean, signedSum]
  · have hB' : 0 < B := lt_of_le_of_ne hB (Ne.symm hzero)
    let a (i : Fin d) := t i / B
    let y (i : Fin d) := a i • x i
    have ha (i : Fin d) : |a i| ≤ 1 := by
      rw [show a i = t i / B from rfl, abs_div, abs_of_nonneg hB,
        div_le_iff₀ hB', one_mul]
      exact ht i
    have heq : (fun i => t i • x i) = fun i => B • y i := by
      funext i
      change t i • x i = B • ((t i / B) • x i)
      rw [smul_smul, mul_comm, div_mul_cancel₀ _ hzero]
    rw [heq]
    have h := rademacherMean_add_smul_le y y B 0 hB le_rfl
    simp only [zero_smul, add_zero, zero_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (rademacherMean_contraction x a ha) hB)

/-- Restricting to any selection of distinct coordinates can only decrease the
uniform Rademacher mean. -/
theorem rademacherMean_embedding_le {d k : ℕ} (x : Fin d → X) (e : Fin k ↪ Fin d) :
    rademacherMean (x ∘ e) ≤ rademacherMean x := by
  classical
  let p (i : Fin d) := i ∈ Set.range e
  let R := {i : Fin d // p i}
  let R' := {i : Fin d // ¬p i}
  let E : Fin k ≃ R := Equiv.ofInjective e e.injective
  let E' : (Fin d → Bool) ≃ (R → Bool) × (R' → Bool) :=
    Equiv.piEquivPiSubtypeProd p (fun _ : Fin d => Bool)
  let h (s : Fin k → Bool) := ‖signedSum (x ∘ e) s‖
  let F (z : (R → Bool) × (R' → Bool)) := h (z.1 ∘ E)
  have hexpect : (𝔼 s : Fin d → Bool, h (s ∘ e)) = rademacherMean (x ∘ e) := by
    calc
      _ = 𝔼 z, F z := Fintype.expect_equiv E' _ _ (fun _ => rfl)
      _ = 𝔼 t : R → Bool, h (t ∘ E) := by
        rw [← Finset.univ_product_univ, Finset.expect_product]
        simp only [F, Fintype.expect_const]
      _ = _ := Fintype.expect_equiv (Equiv.arrowCongr E.symm (Equiv.refl Bool)) _ _ (fun _ => rfl)
  let y (i : Fin d) := if p i then x i else 0
  have hs (s : Fin d → Bool) : signedSum y s = signedSum (x ∘ e) (s ∘ e) := by
    simp only [signedSum, y, smul_ite, smul_zero]
    rw [← Finset.sum_filter]
    have hfilter : (∑ i with p i, realSign (s i) • x i) = ∑ i : R, realSign (s i.val) • x i.val :=
      Finset.sum_subtype _ (by simp [p]) _
    rw [hfilter]
    exact (Equiv.sum_comp E (fun i : R => realSign (s i.val) • x i.val)).symm
  have hy : rademacherMean y = rademacherMean (x ∘ e) := by
    unfold rademacherMean
    simp_rw [hs]
    exact hexpect
  let u (i : Fin d) : ℝ := if p i then 1 else 0
  have hu (i : Fin d) : |u i| ≤ 1 := by
    by_cases hi : p i <;> simp [u, hi]
  have huy : (fun i => u i • x i) = y := by
    funext i
    by_cases hi : p i <;> simp [u, y, hi]
  have hcontract := rademacherMean_contraction x u hu
  rwa [huy, hy] at hcontract

end ScalarPlusNuclear.Proofs


