import ScalarPlusNuclear.Proofs.IsotropicGaussianRows

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ScalarPlusNuclear.Proofs

/-- Apply a coordinate sign pattern to a finite Gaussian row. -/
def gaussianRowSign {d : ℕ} (s : Fin d → Bool) : Hilb ℝ d ≃ₗᵢ[ℝ] Hilb ℝ d :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin d =>
    if s i then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

theorem gaussianRowSign_apply {d : ℕ} (s : Fin d → Bool) (g : Hilb ℝ d) (i : Fin d) :
    gaussianRowSign s g i = (if s i then (1 : ℝ) else -1) * g i := by
  change (if s i then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ) (g i) = _
  cases s i <;> simp

theorem gaussianRowSign_sq_apply {d : ℕ} (s : Fin d → Bool) (g : Hilb ℝ d) (i : Fin d) :
    gaussianRowSign s g i ^ 2 = g i ^ 2 := by
  rw [gaussianRowSign_apply]
  cases s i <;> simp

theorem gaussian_signed_row_sq_average {d n : ℕ} (r : Fin n → Hilb ℝ d) (i : Fin d) :
    (𝔼 p : (Fin d → Bool) × Fin n, gaussianRowSign p.1 (r p.2) i ^ 2) =
      𝔼 t, r t i ^ 2 := by
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp only [gaussianRowSign_sq_apply, Fintype.expect_const]

/-- Sign symmetrization preserves the uniform error of Gaussian quadrature. -/
theorem gaussian_sign_average {d n : ℕ} (r : Fin n → Hilb ℝ d) {ε : ℝ}
    (hr : ∀ (φ : Hilb ℝ d → ℝ), LipschitzWith 1 φ → φ 0 = 0 →
      |(𝔼 t, φ (r t)) - ∫ x, φ x ∂stdGaussian (Hilb ℝ d)| < ε)
    (φ : Hilb ℝ d → ℝ) (hφ : LipschitzWith 1 φ) (hφ₀ : φ 0 = 0) :
    |(𝔼 p : (Fin d → Bool) × Fin n, φ (gaussianRowSign p.1 (r p.2))) -
      ∫ x, φ x ∂stdGaussian (Hilb ℝ d)| < ε := by
  let μ := stdGaussian (Hilb ℝ d)
  let I := ∫ x, φ x ∂μ
  have hsign (s : Fin d → Bool) : |(𝔼 t, φ (gaussianRowSign s (r t))) - I| < ε := by
    have hinv : (∫ x, φ (gaussianRowSign s x) ∂μ) = I := by
      rw [← integral_map (gaussianRowSign s).continuous.measurable.aemeasurable
        hφ.continuous.aestronglyMeasurable, stdGaussian_map (gaussianRowSign s)]
    have hlip : LipschitzWith 1 (φ ∘ gaussianRowSign s) := by
      simpa using hφ.comp (gaussianRowSign s).isometry.lipschitzWith
    have h := hr (φ ∘ gaussianRowSign s) hlip (by simp [hφ₀])
    simpa only [Function.comp_apply, ← show μ = stdGaussian (Hilb ℝ d) from rfl, hinv] using h
  change |(𝔼 p : (Fin d → Bool) × Fin n, φ (gaussianRowSign p.1 (r p.2))) - I| < ε
  rw [← Finset.univ_product_univ, Finset.expect_product,
    ← Fintype.expect_const (ι := Fin d → Bool) I, ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans_lt ?_
  exact Finset.expect_lt (fun s _ => (hsign s).le)
    ⟨fun _ => true, Finset.mem_univ _, hsign _⟩

/-- Uniform Gaussian quadrature with exact coordinate variances and a full sign cube. -/
theorem exists_gaussian_sign_rows (d : ℕ) [NeZero d] (N₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (r : Fin n → Hilb ℝ d), N₀ < n ∧
      (∀ i : Fin d, (𝔼 t, r t i ^ 2) = 1) ∧
      (∀ (φ : Hilb ℝ d → ℝ), LipschitzWith 1 φ → φ 0 = 0 →
        |(𝔼 p : (Fin d → Bool) × Fin n, φ (gaussianRowSign p.1 (r p.2))) -
          ∫ x, φ x ∂stdGaussian (Hilb ℝ d)| < ε) := by
  obtain ⟨n, r, hn, hcov, hrow⟩ := exists_isotropic_gaussian_rows d N₀ hε
  refine ⟨n, r, hn, ?_, gaussian_sign_average r hrow⟩
  intro i
  have h := hcov i i
  rw [ite_eq_left (rfl : i = i)] at h
  simpa only [pow_two] using h

end ScalarPlusNuclear.Proofs
