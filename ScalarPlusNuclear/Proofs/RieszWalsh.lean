import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

noncomputable section

open scoped BigOperators

namespace ScalarPlusNuclear.Proofs

private def walshSign (b : Bool) : ℝ := if b then 1 else -1

def walshCharacter {d : ℕ} (A : Finset (Fin d)) (e : Fin d → Bool) : ℝ :=
  ∏ i ∈ A, walshSign (e i)

private def rieszProduct {d : ℕ} (ε : ℝ) (e : Fin d → Bool) : ℝ :=
  ∏ i, (1 + ε * walshSign (e i))

/-- A signed measure density fixing the first Walsh level and suppressing higher levels. -/
def rieszWalshKernel {d : ℕ} (ε : ℝ) (e : Fin d → Bool) : ℝ :=
  (rieszProduct ε e - 1) / ε

private theorem expect_product_coordinates {d : ℕ} (f : Fin d → Bool → ℝ) :
    (𝔼 e : Fin d → Bool, ∏ i, f i (e i)) = ∏ i, (𝔼 b : Bool, f i b) := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  rw [← Fintype.prod_sum]

private theorem walshCharacter_product_univ {d : ℕ} (A : Finset (Fin d)) (e : Fin d → Bool) :
    walshCharacter A e = ∏ i, if i ∈ A then walshSign (e i) else 1 := by
  classical
  rw [← Finset.prod_filter]
  simp [walshCharacter]

private theorem expect_rieszProduct_mul_walsh {d : ℕ} (ε : ℝ) (A : Finset (Fin d)) :
    (𝔼 e : Fin d → Bool, rieszProduct ε e * walshCharacter A e) = ε ^ A.card := by
  classical
  simp_rw [rieszProduct, walshCharacter_product_univ, ← Finset.prod_mul_distrib]
  rw [expect_product_coordinates (fun i : Fin d => fun b : Bool =>
    (1 + ε * walshSign b) * (if i ∈ A then walshSign b else 1))]
  have h (i : Fin d) : (𝔼 b : Bool,
      (1 + ε * walshSign b) * (if i ∈ A then walshSign b else 1)) =
        if i ∈ A then ε else 1 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
    by_cases hi : i ∈ A <;> simp [hi, walshSign] <;> ring
  simp only [h]
  rw [← Finset.prod_filter]
  simp

private theorem expect_walshCharacter {d : ℕ} (A : Finset (Fin d)) :
    (𝔼 e : Fin d → Bool, walshCharacter A e) = if A = ∅ then 1 else 0 := by
  have h := expect_rieszProduct_mul_walsh 0 A
  simp only [rieszProduct, zero_mul, add_zero, Finset.prod_const_one, one_mul] at h
  rw [h, zero_pow_eq]
  simp [Finset.card_eq_zero]

/-- The exact Walsh coefficients of the finite signed Riesz kernel. -/
theorem rieszWalshKernel_coefficient {d : ℕ} (ε : ℝ) (A : Finset (Fin d)) :
    (𝔼 e : Fin d → Bool, rieszWalshKernel ε e * walshCharacter A e) =
      (ε ^ A.card - (if A = ∅ then 1 else 0)) / ε := by
  have heq (e : Fin d → Bool) : rieszWalshKernel ε e * walshCharacter A e =
      (rieszProduct ε e * walshCharacter A e - walshCharacter A e) / ε := by
    unfold rieszWalshKernel
    ring
  simp only [heq, ← Finset.expect_div, Finset.expect_sub_distrib,
    expect_rieszProduct_mul_walsh, expect_walshCharacter]

theorem rieszWalshKernel_singleton {d : ℕ} {ε : ℝ} (hε : ε ≠ 0) (i : Fin d) :
    (𝔼 e : Fin d → Bool, rieszWalshKernel ε e * walshCharacter {i} e) = 1 := by
  rw [rieszWalshKernel_coefficient]
  simp [hε]

theorem rieszWalshKernel_higher_le {d : ℕ} {ε : ℝ} (hε : 0 < ε) (hε₀ : ε ≤ 1)
    {A : Finset (Fin d)} (hA : 2 ≤ A.card) :
    |𝔼 e : Fin d → Bool, rieszWalshKernel ε e * walshCharacter A e| ≤ ε := by
  have hne : A ≠ ∅ := by
    intro h
    simp [h] at hA
  simp only [rieszWalshKernel_coefficient, hne, ite_false, sub_zero]
  rw [abs_of_nonneg (div_nonneg (pow_nonneg hε.le _) hε.le), div_le_iff₀ hε]
  simpa only [pow_two] using pow_le_pow_of_le_one hε.le hε₀ hA

theorem rieszWalshKernel_L1_bound {d : ℕ} {ε : ℝ} (hε : 0 < ε) (hε₀ : ε ≤ 1) :
    (𝔼 e : Fin d → Bool, |rieszWalshKernel ε e|) ≤ 2 / ε := by
  have hp (e : Fin d → Bool) : 0 ≤ rieszProduct ε e := by
    unfold rieszProduct
    refine Finset.prod_nonneg fun i _ => ?_
    cases e i <;> simp [walshSign] <;> linarith
  have hmean : (𝔼 e : Fin d → Bool, rieszProduct ε e) = 1 := by
    simpa only [walshCharacter, Finset.prod_empty, mul_one, Finset.card_empty, pow_zero] using
      expect_rieszProduct_mul_walsh ε (∅ : Finset (Fin d))
  calc
    _ ≤ 𝔼 e : Fin d → Bool, (rieszProduct ε e + 1) / ε := by
      apply Finset.expect_le_expect
      intro e _
      rw [rieszWalshKernel, abs_div, abs_of_pos hε]
      apply div_le_div_of_nonneg_right _ hε.le
      rw [abs_le]
      constructor <;> linarith [hp e]
    _ = _ := by rw [← Finset.expect_div, Finset.expect_add_distrib, Fintype.expect_const, hmean]; norm_num

/-- The coordinate signs on the uniform sign cube are orthonormal. -/
theorem expect_coordinateSign_mul {d : ℕ} (i j : Fin d) :
    (𝔼 e : Fin d → Bool, (if e i then (1 : ℝ) else -1) *
      (if e j then (1 : ℝ) else -1)) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    have ha (e : Fin d → Bool) : (if e i then (1 : ℝ) else -1) *
        (if e i then (1 : ℝ) else -1) = 1 := by cases e i <;> norm_num
    simp only [ha, ite_true, Fintype.expect_const]
  · have ha (e : Fin d → Bool) : (if e i then (1 : ℝ) else -1) *
        (if e j then (1 : ℝ) else -1) = walshCharacter {i,j} e := by
      rw [walshCharacter, Finset.prod_pair h]
      rfl
    simp only [ha, expect_walshCharacter, h, ite_false]
    simp

def walshCoefficient {d : ℕ} (f : (Fin d → Bool) → ℝ) (A : Finset (Fin d)) : ℝ :=
  𝔼 e : Fin d → Bool, f e * walshCharacter A e

private theorem walsh_expect_mul {d : ℕ} (A B : Finset (Fin d)) :
    (𝔼 e : Fin d → Bool, walshCharacter A e * walshCharacter B e) =
      if A = B then 1 else 0 := by
  classical
  simp_rw [walshCharacter_product_univ, ← Finset.prod_mul_distrib]
  rw [expect_product_coordinates (fun i : Fin d => fun b : Bool =>
    (if i ∈ A then walshSign b else 1) * (if i ∈ B then walshSign b else 1))]
  have h (i : Fin d) : (𝔼 b : Bool,
      (if i ∈ A then walshSign b else 1) * (if i ∈ B then walshSign b else 1)) =
      if (i ∈ A ↔ i ∈ B) then 1 else 0 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> norm_num [ha, hb, walshSign]
  simp only [h]
  by_cases hab : A = B
  · subst B
    simp
  · rw [ite_eq_right hab]
    obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ A ↔ i ∈ B) := by
      simpa only [Finset.ext_iff, not_forall] using hab
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem sum_walsh_pair {d : ℕ} (e f : Fin d → Bool) :
    (∑ A : Finset (Fin d), walshCharacter A e * walshCharacter A f) =
      if e = f then (Fintype.card (Fin d → Bool) : ℝ) else 0 := by
  classical
  simp_rw [walshCharacter, ← Finset.prod_mul_distrib]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  have h (i : Fin d) : 1 + walshSign (e i) * walshSign (f i) =
      if e i = f i then 2 else 0 := by
    cases e i <;> cases f i <;> norm_num [walshSign]
  simp only [h]
  by_cases hef : e = f
  · subst f
    simp [Fintype.card_bool]
  · rw [ite_eq_right hef]
    obtain ⟨i, hi⟩ : ∃ i, e i ≠ f i := by
      simpa only [funext_iff, not_forall] using hef
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Fourier inversion for a real table on the finite sign cube. -/
theorem walsh_inversion {d : ℕ} (f : (Fin d → Bool) → ℝ) (e : Fin d → Bool) :
    (∑ A : Finset (Fin d), walshCoefficient f A * walshCharacter A e) = f e := by
  classical
  calc
    _ = 𝔼 b : Fin d → Bool, f b * (∑ A : Finset (Fin d),
          walshCharacter A b * walshCharacter A e) := by
      simp only [walshCoefficient, Finset.expect_mul, ← Finset.expect_sum_comm,
        Finset.mul_sum, mul_assoc]
    _ = _ := by
      simp only [sum_walsh_pair, mul_ite, mul_zero, Fintype.expect_eq_sum_div_card,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hcard : (Fintype.card (Fin d → Bool) : ℝ) ≠ 0 := by
        exact_mod_cast Fintype.card_pos.ne'
      exact mul_div_cancel_right₀ _ hcard

private theorem walsh_coeff_synthesis {d : ℕ} (a : Finset (Fin d) → ℝ) (B : Finset (Fin d)) :
    walshCoefficient (fun e => ∑ A : Finset (Fin d), a A * walshCharacter A e) B = a B := by
  classical
  simp only [walshCoefficient, Finset.sum_mul, mul_assoc, Finset.expect_sum_comm,
    ← Finset.mul_expect, walsh_expect_mul, mul_ite, mul_one, mul_zero]
  simp

/-- Parseval's identity for the normalized counting measure on the sign cube. -/
theorem walsh_parseval {d : ℕ} (f : (Fin d → Bool) → ℝ) :
    (𝔼 e : Fin d → Bool, (f e) ^ 2) = ∑ A : Finset (Fin d), (walshCoefficient f A) ^ 2 := by
  calc
    _ = 𝔼 e : Fin d → Bool, (∑ A : Finset (Fin d),
          walshCoefficient f A * walshCharacter A e) * f e := by
      simp only [walsh_inversion, pow_two]
    _ = _ := by
      simp only [Finset.sum_mul, Finset.expect_sum_comm, mul_assoc, ← Finset.mul_expect,
        pow_two, walshCoefficient]
      congr 1
      funext A
      have hm : (fun i => walshCharacter A i * f i) =
          (fun i => f i * walshCharacter A i) := funext fun i => mul_comm _ _
      rw [hm]

/-- Applying the Riesz Fourier multiplier to a scalar table with no singleton
coefficients reduces its normalized squared L² norm by a factor at most `ε ^ 2`. -/
theorem rieszWalsh_residual_l2 {d : ℕ} {ε : ℝ} (hε : 0 < ε) (hε₀ : ε ≤ 1)
    (f : (Fin d → Bool) → ℝ) (hf : ∀ i : Fin d, walshCoefficient f {i} = 0) :
    (𝔼 e : Fin d → Bool, (∑ A : Finset (Fin d),
        walshCoefficient (rieszWalshKernel ε) A *
        walshCoefficient f A * walshCharacter A e) ^ 2) ≤
      ε ^ 2 * (𝔼 e : Fin d → Bool, (f e) ^ 2) := by
  rw [walsh_parseval, walsh_parseval, Finset.mul_sum]
  simp only [walsh_coeff_synthesis]
  refine Finset.sum_le_sum fun A _ => ?_
  rw [mul_pow]
  by_cases hA : A.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hA
    simp [hf i]
  · have hcoef : |walshCoefficient (rieszWalshKernel ε) A| ≤ ε := by
      by_cases h0 : A = ∅
      · subst A
        simp [walshCoefficient, rieszWalshKernel_coefficient, hε.le]
      · exact rieszWalshKernel_higher_le hε hε₀ (by
          have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
          omega)
    have hsquare : walshCoefficient (rieszWalshKernel ε) A ^ 2 ≤ ε ^ 2 :=
      sq_le_sq.mpr (hcoef.trans_eq (abs_of_pos hε).symm)
    exact mul_le_mul_of_nonneg_right hsquare (sq_nonneg _)

private def walshFlip {d : ℕ} (b : Fin d → Bool) : (Fin d → Bool) ≃ (Fin d → Bool) where
  toFun e i := if b i then e i else !(e i)
  invFun e i := if b i then e i else !(e i)
  left_inv e := by funext i; cases hb : b i <;> simp [hb]
  right_inv e := by funext i; cases hb : b i <;> simp [hb]

private theorem walsh_character_flip {d : ℕ} (A : Finset (Fin d)) (b e : Fin d → Bool) :
    walshCharacter A (walshFlip b e) = walshCharacter A b * walshCharacter A e := by
  simp only [walshCharacter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hb : b i <;> cases he : e i <;> norm_num [walshFlip, walshSign, hb, he]

/-- Convolution on the sign cube with respect to normalized counting measure. -/
def walshConvolution {d : ℕ} {X : Type} [AddCommGroup X] [Module ℝ X]
    (k : (Fin d → Bool) → ℝ) (f : (Fin d → Bool) → X) (e : Fin d → Bool) : X :=
  (Fintype.card (Fin d → Bool) : ℝ)⁻¹ • ∑ b : Fin d → Bool, k b • f (walshFlip b e)

theorem map_walshConvolution {d : ℕ} {X Z : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Z] [Module ℝ Z] (L : X →ₗ[ℝ] Z) (k : (Fin d → Bool) → ℝ)
    (f : (Fin d → Bool) → X) (e : Fin d → Bool) :
    L (walshConvolution k f e) = walshConvolution k (fun b => L (f b)) e := by
  simp only [walshConvolution, map_smul, map_sum]

theorem walshConvolution_fourier {d : ℕ} (k f : (Fin d → Bool) → ℝ) (e : Fin d → Bool) :
    walshConvolution k f e = ∑ A : Finset (Fin d),
      walshCoefficient k A * walshCoefficient f A * walshCharacter A e := by
  calc
    _ = 𝔼 b : Fin d → Bool, k b * f (walshFlip b e) := by
      rw [Fintype.expect_eq_sum_div_card, walshConvolution, smul_eq_mul, div_eq_inv_mul]
      simp only [smul_eq_mul]
    _ = 𝔼 b : Fin d → Bool, ∑ A : Finset (Fin d),
        (k b * walshCharacter A b) * (walshCoefficient f A * walshCharacter A e) := by
      congr 1
      funext b
      rw [← walsh_inversion f (walshFlip b e), Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [walsh_character_flip]
      ring
    _ = _ := by
      simp only [Finset.expect_sum_comm, ← Finset.expect_mul]
      simp only [walshCoefficient, mul_assoc]

theorem walshConvolution_coefficient {d : ℕ} (k f : (Fin d → Bool) → ℝ)
    (A : Finset (Fin d)) :
    walshCoefficient (walshConvolution k f) A = walshCoefficient k A * walshCoefficient f A := by
  have heq : walshConvolution k f = fun e => ∑ B : Finset (Fin d),
      (walshCoefficient k B * walshCoefficient f B) * walshCharacter B e :=
    funext (walshConvolution_fourier k f)
  rw [heq, walsh_coeff_synthesis]

/-- Young's convolution bound on the finite sign cube, for arbitrary normed
real ranges. The same constant holds after normalizing the L² norm. -/
theorem walshConvolution_norm_le {d : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (k : (Fin d → Bool) → ℝ) (f : (Fin d → Bool) → X) :
    ‖WithLp.toLp 2 (walshConvolution k f)‖ ≤
      (𝔼 b : Fin d → Bool, |k b|) * ‖WithLp.toLp 2 f‖ := by
  let V (b : Fin d → Bool) : PiLp 2 (fun _ : Fin d → Bool => X) :=
    WithLp.toLp 2 fun e => f (walshFlip b e)
  have hV (b : Fin d → Bool) : ‖V b‖ = ‖WithLp.toLp 2 f‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    exact Fintype.sum_equiv (walshFlip b) (fun e => ‖f (walshFlip b e)‖ ^ 2)
      (fun e => ‖f e‖ ^ 2) (fun _ => rfl)
  let N : ℝ := Fintype.card (Fin d → Bool)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hform : WithLp.toLp 2 (walshConvolution k f) = N⁻¹ • ∑ b, k b • V b := by
    apply PiLp.ext
    intro e
    simp only [walshConvolution, N, V, WithLp.ofLp_smul, WithLp.ofLp_sum,
      Pi.smul_apply, Finset.sum_apply]
  rw [hform, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN)]
  calc
    _ ≤ N⁻¹ * ∑ b, ‖k b • V b‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN)
    _ = _ := by
      simp only [norm_smul, hV, ← Finset.sum_mul, Fintype.expect_eq_sum_div_card, Real.norm_eq_abs]
      change N⁻¹ * ((∑ b, |k b|) * ‖WithLp.toLp 2 f‖) = _
      rw [← mul_assoc, ← div_eq_inv_mul]

/-- The scalar convolution estimate needed to control the higher-order
remainder after the Riesz multiplier. -/
theorem rieszWalsh_convolution_residual_l2 {d : ℕ} {ε : ℝ} (hε : 0 < ε) (hε₀ : ε ≤ 1)
    (f : (Fin d → Bool) → ℝ) (hf : ∀ i : Fin d, walshCoefficient f {i} = 0) :
    (𝔼 e : Fin d → Bool, (walshConvolution (rieszWalshKernel ε) f e) ^ 2) ≤
      ε ^ 2 * (𝔼 e : Fin d → Bool, (f e) ^ 2) := by
  simp only [walshConvolution_fourier]
  exact rieszWalsh_residual_l2 hε hε₀ f hf

theorem walsh_plancherel {d : ℕ} (f g : (Fin d → Bool) → ℝ) :
    (𝔼 e : Fin d → Bool, f e * g e) =
      ∑ A : Finset (Fin d), walshCoefficient f A * walshCoefficient g A := by
  calc
    _ = 𝔼 e : Fin d → Bool, (∑ A : Finset (Fin d),
          walshCoefficient f A * walshCharacter A e) * g e := by
      simp only [walsh_inversion]
    _ = _ := by
      simp only [Finset.sum_mul, Finset.expect_sum_comm, mul_assoc, ← Finset.mul_expect,
        walshCoefficient]
      congr 1
      funext A
      have hm : (fun i => walshCharacter A i * g i) =
          (fun i => g i * walshCharacter A i) := funext fun i => mul_comm _ _
      rw [hm]

/-- The scalar table after its singleton Walsh component is removed. -/
def walshHigher {d : ℕ} (f : (Fin d → Bool) → ℝ) (e : Fin d → Bool) : ℝ :=
  f e - ∑ A : Finset (Fin d), (if A.card = 1 then walshCoefficient f A else 0) *
    walshCharacter A e

/-- The singleton-free part of a Banach-valued sign table. -/
def walshHigherVector {d : ℕ} {X : Type} [AddCommGroup X] [Module ℝ X]
    (f : (Fin d → Bool) → X) (e : Fin d → Bool) : X :=
  f e - ∑ A : Finset (Fin d), if A.card = 1 then
    walshCharacter A e • ((Fintype.card (Fin d → Bool) : ℝ)⁻¹ •
      ∑ b : Fin d → Bool, walshCharacter A b • f b) else 0

theorem eval_walshHigherVector {d : ℕ} {X : Type} [AddCommGroup X] [Module ℝ X]
    (L : X →ₗ[ℝ] ℝ) (f : (Fin d → Bool) → X) (e : Fin d → Bool) :
    L (walshHigherVector f e) = walshHigher (fun b => L (f b)) e := by
  simp only [walshHigherVector, walshHigher, map_sub, map_sum, apply_ite, map_zero, map_smul,
    smul_eq_mul, walshCoefficient, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, ite_mul, zero_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro A _
  split_ifs
  · simp only [mul_comm (walshCharacter A _) (L (f _))]
    exact mul_comm _ _
  · rfl

theorem walshHigher_coefficient {d : ℕ} (f : (Fin d → Bool) → ℝ) (A : Finset (Fin d)) :
    walshCoefficient (walshHigher f) A = if A.card = 1 then 0 else walshCoefficient f A := by
  have h : walshCoefficient (walshHigher f) A = walshCoefficient f A -
      walshCoefficient (fun e => ∑ B : Finset (Fin d),
        (if B.card = 1 then walshCoefficient f B else 0) * walshCharacter B e) A := by
    simp only [walshCoefficient, walshHigher, sub_mul, Finset.expect_sub_distrib]
  rw [h, walsh_coeff_synthesis]
  split_ifs <;> ring

theorem walshHigher_norm_l2 {d : ℕ} (f : (Fin d → Bool) → ℝ) :
    (𝔼 e : Fin d → Bool, (walshHigher f e) ^ 2) ≤ (𝔼 e : Fin d → Bool, (f e) ^ 2) := by
  rw [walsh_parseval, walsh_parseval]
  refine Finset.sum_le_sum fun A _ => ?_
  rw [walshHigher_coefficient]
  split_ifs
  · simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using sq_nonneg (walshCoefficient f A)
  · exact le_rfl

/-- Cross-pairing in Pisier's one-step construction. The singleton term has
exact coefficient one. The remaining pairing comes entirely from the
singleton-free parts of both tables. -/
theorem rieszWalsh_pairing_split {d : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    (f g : (Fin d → Bool) → ℝ) :
    (𝔼 e : Fin d → Bool, walshConvolution (rieszWalshKernel ε) f e * g e) =
      (∑ A : Finset (Fin d), if A.card = 1 then
        walshCoefficient f A * walshCoefficient g A else 0) +
      (𝔼 e : Fin d → Bool, walshConvolution (rieszWalshKernel ε) (walshHigher f) e *
        walshHigher g e) := by
  rw [walsh_plancherel, walsh_plancherel, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [walshConvolution_coefficient, walshHigher_coefficient]
  by_cases hA : A.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hA
    have hk : walshCoefficient (rieszWalshKernel ε) ({i} : Finset (Fin d)) = 1 :=
      rieszWalshKernel_singleton hε i
    simp [hk]
  · simp [hA]

end ScalarPlusNuclear.Proofs
