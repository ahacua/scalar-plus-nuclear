import ScalarPlusNuclear.Proofs.GaussianRows
import Mathlib.Algebra.Order.BigOperators.Expect

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ScalarPlusNuclear.Proofs

private theorem stdGaussian_integral_norm_sq (d : ℕ) :
    (∫ g : Hilb ℝ d, ‖g‖ ^ 2 ∂stdGaussian (Hilb ℝ d)) = d := by
  let μ := stdGaussian (Hilb ℝ d)
  have hmap (i : Fin d) : μ.map (fun g : Hilb ℝ d => g i) = gaussianReal 0 1 := by
    classical
    change (stdGaussian (Hilb ℝ d)).map (fun g : Hilb ℝ d => g i) = _
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    change (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (fun g => g i) = _
    simp [Measure.pi_map_eval]
  have hint : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) := by
    simpa only [sq_abs, id_eq] using
      integrable_pow_abs_of_mem_interior_integrableExpSet
        (X := (id : ℝ → ℝ)) (μ := gaussianReal 0 1) (by simp) 2
  have hcoord (i : Fin d) : (∫ g : Hilb ℝ d, g i ^ 2 ∂μ) = 1 := by
    rw [← integral_map (by fun_prop : AEMeasurable (fun g : Hilb ℝ d => g i) μ)
      (by fun_prop : AEStronglyMeasurable (fun t : ℝ => t ^ 2)
        (μ.map (fun g : Hilb ℝ d => g i))), hmap]
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero measurable_id.aemeasurable (by simp)] at h
    simpa using h
  have hcoordInt (i : Fin d) : Integrable (fun g : Hilb ℝ d => g i ^ 2) μ := by
    apply (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun t : ℝ => t ^ 2)
      (μ.map (fun g : Hilb ℝ d => g i))) (by fun_prop)).mp
    rwa [hmap]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => hcoordInt i)]
  simp [hcoord, μ]

private def rowShift {d : ℕ} [NeZero d] (k : Fin d) : Hilb ℝ d ≃ₗᵢ[ℝ] Hilb ℝ d :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.addLeft k).symm

private theorem rowShift_apply {d : ℕ} [NeZero d] (k i : Fin d) (g : Hilb ℝ d) :
    rowShift k g i = g (k + i) := rfl

private def rowSign {d : ℕ} (e : Fin d → Bool) : Hilb ℝ d ≃ₗᵢ[ℝ] Hilb ℝ d :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin d =>
    if e i then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

private theorem rowSign_apply {d : ℕ} (e : Fin d → Bool) (g : Hilb ℝ d) (i : Fin d) :
    rowSign e g i = (if e i then (1 : ℝ) else -1) * g i := by
  change (if e i then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ) (g i) = _
  cases e i <;> simp

private def rowToggle {d : ℕ} (i : Fin d) : (Fin d → Bool) ≃ (Fin d → Bool) := by
  let flip (e : Fin d → Bool) (j : Fin d) := if j = i then !e j else e j
  have h : Function.Involutive flip := by
    intro e
    funext j
    by_cases e' : j = i <;> simp [flip, e']
  exact ⟨flip, flip, h, h⟩

private theorem rowSign_mul_expect {d : ℕ} (g : Hilb ℝ d) (i j : Fin d) :
    (𝔼 e : Fin d → Bool, rowSign e g i * rowSign e g j) =
      if i = j then g i ^ 2 else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    have he (e : Fin d → Bool) : rowSign e g i * rowSign e g i = g i ^ 2 := by
      simp only [rowSign_apply]
      split <;> ring
    simp only [he, Fintype.expect_const]
  · rw [ite_eq_right h]
    let f (e : Fin d → Bool) := rowSign e g i * rowSign e g j
    have he (e : Fin d → Bool) : f e = -f (rowToggle i e) := by
      cases hi : e i <;> cases hj : e j <;>
        simp [f, rowToggle, rowSign_apply, hi, hj, Ne.symm h]
    have hf : (𝔼 e, f e) = 𝔼 e, -f e := Fintype.expect_equiv (rowToggle i) f (fun e => -f e) he
    rw [Finset.expect_neg_distrib] at hf
    change (𝔼 e, f e) = 0
    linarith

private theorem rowShift_sq_expect {d : ℕ} [NeZero d] (g : Hilb ℝ d) (i : Fin d) :
    (𝔼 k : Fin d, rowShift k g i ^ 2) = ‖g‖ ^ 2 / d := by
  calc
    _ = 𝔼 k : Fin d, g k ^ 2 :=
      Fintype.expect_equiv (Equiv.addRight i) _ _ (fun k => by rw [rowShift_apply]; rfl)
    _ = _ := by rw [Fintype.expect_eq_sum_div_card, EuclideanSpace.real_norm_sq_eq]; simp

private theorem gaussianRowPrefixAverage_fin {E : Type} (rows : ℕ → E) (n : ℕ)
    (φ : E → ℝ) : gaussianRowPrefixAverage rows n φ = 𝔼 j : Fin n, φ (rows j.val) := by
  rw [gaussianRowPrefixAverage, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun j => φ (rows j))]

private theorem expect_prod {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι × κ → ℝ) :
    (𝔼 x, f x) = 𝔼 i, 𝔼 j, f (i, j) := by
  rw [← Finset.univ_product_univ, Finset.expect_product]

private theorem expect_abs_sub_le_const {ι : Type} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) (m ε : ℝ) (hf : ∀ i, |f i - m| < ε) :
    |(𝔼 i, f i) - m| < ε := by
  rw [← Fintype.expect_const (ι := ι) m, ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans_lt ?_
  exact Finset.expect_lt (fun i _ => (hf i).le) ⟨Classical.choice inferInstance, Finset.mem_univ _, hf _⟩

/-- Equal-weight isotropic quadrature for standard Gaussian measure, uniform over
all normalized 1-Lipschitz tests, in every positive finite dimension. -/
theorem exists_isotropic_gaussian_rows (d : ℕ) [NeZero d] (N₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (r : Fin n → Hilb ℝ d), N₀ < n ∧
      (∀ i j : Fin d, (𝔼 t, r t i * r t j) = if i = j then 1 else 0) ∧
      (∀ (φ : Hilb ℝ d → ℝ), LipschitzWith 1 φ → φ 0 = 0 →
        |(𝔼 t, φ (r t)) - ∫ x, φ x ∂stdGaussian (Hilb ℝ d)| < ε) := by
  classical
  let μ := stdGaussian (Hilb ℝ d)
  let D : ℝ := d
  let M := ∫ x : Hilb ℝ d, ‖x‖ ∂μ
  have hD : 0 < D := by
    change (0 : ℝ) < (d : ℝ)
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  let c (t : ℝ) := (Real.sqrt (t / D))⁻¹
  have hcD : c D = 1 := by simp [c, hD.ne']
  have hccont : ContinuousAt c D := by
    apply ContinuousAt.inv₀ ((Real.continuous_sqrt.continuousAt).comp
      (continuous_id.div_const D).continuousAt)
    simp [hD.ne']
  let η := ε / (2 * (M + 1))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ₀, hδ₀, hδc⟩ := Metric.continuousAt_iff.mp hccont η hη
  let δ := min δ₀ (min (ε / 2) (min 1 (D / 2)))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδa : δ ≤ δ₀ := min_le_left _ _
  have hδb : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδone : δ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδD : δ ≤ D / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨n, rows, hn, hTest, hMom⟩ := exists_approximate_gaussian_rows d N₀ hδ
  let a (t : Fin n) := rows t.val
  let T := 𝔼 t, ‖a t‖ ^ 2
  have hnpos : 0 < n := Nat.zero_lt_of_lt hn
  let : NeZero n := ⟨hnpos.ne'⟩
  have hT : |T - D| < δ := by
    rwa [stdGaussian_integral_norm_sq, gaussianRowPrefixAverage_fin] at hMom
  have hTpos : 0 < T := by linarith [(abs_lt.mp hT).1]
  have hc : |c T - 1| < η := by
    have h := hδc (x := T) (by rw [Real.dist_eq]; exact hT.trans_le hδa)
    simpa only [Real.dist_eq, hcD] using h
  have hcsq : c T ^ 2 * (T / D) = 1 := by
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  let ι := Fin n × Fin d × (Fin d → Bool)
  let R (k : Fin d) (e : Fin d → Bool) := (rowShift k).trans (rowSign e)
  let r₀ (p : ι) := R p.2.1 p.2.2 (a p.1)
  let r (p : ι) := c T • r₀ p
  have hmean (φ : Hilb ℝ d → ℝ) (hφ : LipschitzWith 1 φ) (hφ₀ : φ 0 = 0) :
      |(𝔼 p, φ (r₀ p)) - ∫ x, φ x ∂μ| < δ := by
    have hInv (k : Fin d) (e : Fin d → Bool) :
        (∫ x, φ (R k e x) ∂μ) = ∫ x, φ x ∂μ := by
      rw [← integral_map (R k e).continuous.measurable.aemeasurable
        hφ.continuous.aestronglyMeasurable, stdGaussian_map (R k e)]
    have ht (k : Fin d) (e : Fin d → Bool) :
        |(𝔼 j, φ (R k e (a j))) - ∫ x, φ x ∂μ| < δ := by
      have hl : LipschitzWith 1 (φ ∘ R k e) := by
        simpa using hφ.comp (R k e).isometry.lipschitzWith
      have h := hTest (φ ∘ R k e) hl (by simp [hφ₀])
      rw [gaussianRowPrefixAverage_fin] at h
      simp only [Function.comp_apply, ← show μ = stdGaussian (Hilb ℝ d) from rfl, hInv] at h
      exact h
    change |(𝔼 p : Fin n × Fin d × (Fin d → Bool), φ (r₀ p)) - ∫ x, φ x ∂μ| < δ
    simp_rw [expect_prod]
    dsimp only [r₀]
    rw [Finset.expect_comm]
    refine expect_abs_sub_le_const _ _ _ fun k => ?_
    rw [Finset.expect_comm]
    exact expect_abs_sub_le_const _ _ _ (ht k)
  have hcov (i j : Fin d) : (𝔼 p, r p i * r p j) = if i = j then 1 else 0 := by
    have hr (p : ι) : r p i * r p j = (c T ^ 2) * (r₀ p i * r₀ p j) := by
      change (c T * r₀ p i) * (c T * r₀ p j) = _
      ring
    simp_rw [hr, ← Finset.mul_expect]
    change c T ^ 2 * (𝔼 p : Fin n × Fin d × (Fin d → Bool), r₀ p i * r₀ p j) = _
    simp_rw [expect_prod]
    change c T ^ 2 * (𝔼 t : Fin n, 𝔼 k : Fin d, 𝔼 e : Fin d → Bool,
      rowSign e (rowShift k (a t)) i * rowSign e (rowShift k (a t)) j) = _
    simp_rw [rowSign_mul_expect]
    by_cases hij : i = j
    · simp_rw [ite_eq_left hij, rowShift_sq_expect, ← Finset.expect_div]
      exact hcsq
    · simp [hij]
  have hscaled (φ : Hilb ℝ d → ℝ) (hφ : LipschitzWith 1 φ) (hφ₀ : φ 0 = 0) :
      |(𝔼 p, φ (r p)) - ∫ x, φ x ∂μ| < ε := by
    have hrow (p : ι) : |φ (r p) - φ (r₀ p)| ≤ |c T - 1| * ‖r₀ p‖ := by
      have h := hφ.dist_le_mul (r p) (r₀ p)
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, show r p - r₀ p =
        (c T - 1) • r₀ p by simp [r, sub_smul], norm_smul, Real.norm_eq_abs] at h
      exact h
    have hnormAvg : (𝔼 p, ‖r₀ p‖) ≤ M + 1 := by
      have h := (abs_lt.mp (hmean norm lipschitzWith_one_norm norm_zero)).2
      linarith
    have hb : |(𝔼 p, φ (r p)) - (𝔼 p, φ (r₀ p))| < ε / 2 := by
      rw [← Finset.expect_sub_distrib]
      calc
        _ ≤ 𝔼 p, |φ (r p) - φ (r₀ p)| := Finset.abs_expect_le _ _
        _ ≤ 𝔼 p, |c T - 1| * ‖r₀ p‖ := Finset.expect_le_expect (fun p _ => hrow p)
        _ = |c T - 1| * (𝔼 p, ‖r₀ p‖) := (Finset.mul_expect _ _ _).symm
        _ ≤ |c T - 1| * (M + 1) := mul_le_mul_of_nonneg_left hnormAvg (abs_nonneg _)
        _ < η * (M + 1) := mul_lt_mul_of_pos_right hc (by positivity)
        _ = ε / 2 := by unfold η; field_simp
    have h := abs_add_le ((𝔼 p, φ (r p)) - (𝔼 p, φ (r₀ p)))
      ((𝔼 p, φ (r₀ p)) - ∫ x, φ x ∂μ)
    rw [sub_add_sub_cancel] at h
    linarith [hmean φ hφ hφ₀]
  let equiv := Fintype.equivFin ι
  have hinj : Function.Injective (fun j : Fin n => (⟨j, 0, fun _ => true⟩ : ι)) :=
    fun _ _ h => congrArg Prod.fst h
  have hcard : n ≤ Fintype.card ι := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  refine ⟨Fintype.card ι, r ∘ equiv.symm, hn.trans_le hcard, ?_, ?_⟩
  · intro i j
    rw [← Fintype.expect_equiv equiv (fun p => r p i * r p j) _ (fun p => by simp)]
    exact hcov i j
  · intro φ hφ hφ₀
    rw [← Fintype.expect_equiv equiv (fun p => φ (r p)) _ (fun p => by simp)]
    exact hscaled φ hφ hφ₀

end ScalarPlusNuclear.Proofs
