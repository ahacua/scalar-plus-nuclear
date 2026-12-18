import ScalarPlusNuclear.Proofs.FrameCorrection
import ScalarPlusNuclear.Proofs.GaussianRows
import Mathlib.Analysis.CStarAlgebra.Matrix

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace NNReal Topology

namespace ScalarPlusNuclear.Proofs

/-- Empirical covariance operator for a finite sample of Euclidean rows. -/
def empiricalRowGram {d n : ℕ} (r : Fin n → Hilb ℝ d) : Hilb ℝ d →L[ℝ] Hilb ℝ d :=
  (n : ℝ)⁻¹ • ∑ t, InnerProductSpace.rankOne ℝ (r t) (r t)

theorem inner_empiricalRowGram {d n : ℕ} (r : Fin n → Hilb ℝ d) (x y : Hilb ℝ d) :
    ⟪x, empiricalRowGram r y⟫_ℝ =
      (∑ t, ⟪x, r t⟫_ℝ * ⟪r t, y⟫_ℝ) / (n : ℝ) := by
  simp [empiricalRowGram, sum_apply, inner_sum, real_inner_smul_right, div_eq_inv_mul,
    mul_comm]

theorem empiricalRowGram_isSymmetric {d n : ℕ} (r : Fin n → Hilb ℝ d) :
    (empiricalRowGram r).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪empiricalRowGram r x, y⟫_ℝ = ⟪x, empiricalRowGram r y⟫_ℝ
  rw [real_inner_comm y (empiricalRowGram r x), inner_empiricalRowGram,
    inner_empiricalRowGram]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [real_inner_comm (r t) y, real_inner_comm x (r t), mul_comm]

theorem empiricalRowGram_eq_toEuclideanCLM {d n : ℕ} (r : Fin n → Hilb ℝ d) :
    empiricalRowGram r = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
      (fun i j : Fin d => (∑ t, r t i * r t j) / (n : ℝ)) := by
  let A : Matrix (Fin d) (Fin d) ℝ := fun i j => (∑ t, r t i * r t j) / (n : ℝ)
  let T := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A
  change empiricalRowGram r = T
  have hb : (empiricalRowGram r).toLinearMap = T.toLinearMap := by
    apply (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext
    intro j
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    change empiricalRowGram r (unitVec ℝ j) = T (unitVec ℝ j)
    ext i
    change (empiricalRowGram r (unitVec ℝ j)) i = (T (unitVec ℝ j)) i
    have hentry : (empiricalRowGram r (unitVec ℝ j)) i = A i j := by
      simpa only [unitVec, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
        starRingEnd_apply, star_trivial, one_mul, mul_one, A] using
        inner_empiricalRowGram r (unitVec ℝ i) (unitVec ℝ j)
    rw [hentry]
    simp only [T, unitVec, EuclideanSpace.single, Matrix.ofLp_toEuclideanCLM, PiLp.ofLp_single,
      Matrix.mulVec_single_one, Matrix.col_apply]
  ext x i
  exact congrArg (fun L : Hilb ℝ d →ₗ[ℝ] Hilb ℝ d => (L x) i) hb

/-- Entrywise strong-law convergence gives convergence of the Gram operators
in operator norm, since the row dimension is fixed. -/
theorem ae_empiricalRowGram_tendsto {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Hilb ℝ d}
    (hX : ∀ i, HasLaw (X i) (stdGaussian (Hilb ℝ d)) P) (hi : iIndepFun X P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => empiricalRowGram (fun t : Fin n => X t.val ω))
      atTop (𝓝 1) := by
  filter_upwards [ae_gaussian_row_gram hX hi] with ω hω
  let f : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Hilb ℝ d →L[ℝ] Hilb ℝ d) :=
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  have hf : Continuous f := f.continuous_of_finiteDimensional
  let A (n : ℕ) : Matrix (Fin d) (Fin d) ℝ := fun i j =>
    gaussianRowPrefixAverage (fun k => X k ω) n (fun g => g i * g j)
  have hA : Tendsto A atTop (𝓝 1) := hω
  have heq : (fun n => empiricalRowGram (fun t : Fin n => X t.val ω)) = f ∘ A := by
    funext n
    rw [empiricalRowGram_eq_toEuclideanCLM]
    change f (fun i j => (∑ t : Fin n, X t.val ω i * X t.val ω j) / (n : ℝ)) = f (A n)
    congr 1
    exact Matrix.ext fun i j => by
      change (∑ t : Fin n, X t.val ω i * X t.val ω j) / (n : ℝ) =
        gaussianRowPrefixAverage (fun k => X k ω) n (fun g => g i * g j)
      rw [gaussianRowPrefixAverage,
        Fin.sum_univ_eq_sum_range (fun k => X k ω i * X k ω j)]
  rw [heq]
  have hOne : f 1 = 1 := map_one (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ))
  simpa only [hOne] using (hf.tendsto 1).comp hA

/-- Near-isotropic rows can be made exactly isotropic, with a bound on the
change in every Lipschitz sample average. -/
theorem exists_normalized_empirical_rows {d n : ℕ} (r : Fin n → Hilb ℝ d)
    (hG : ‖empiricalRowGram r - 1‖ ≤ 1 / 2) :
    ∃ C : Hilb ℝ d →ₗ[ℝ] Hilb ℝ d,
      (∀ i j : Fin d, (∑ t, C (r t) i * C (r t) j) / (n : ℝ) = if i = j then 1 else 0) ∧
      ∀ (φ : Hilb ℝ d → ℝ) (L : ℝ≥0), LipschitzWith L φ →
        |(∑ t, φ (C (r t))) / (n : ℝ) - (∑ t, φ (r t)) / (n : ℝ)| ≤
          (L : ℝ) * (2 * ‖empiricalRowGram r - 1‖) * ((∑ t, ‖r t‖) / (n : ℝ)) := by
  obtain ⟨C, hsym, hcov, hnear⟩ :=
    exists_gram_correction _ (empiricalRowGram_isSymmetric r) hG
  refine ⟨C, ?_, ?_⟩
  · intro i j
    have h := hcov (unitVec ℝ i) (unitVec ℝ j)
    rw [inner_empiricalRowGram] at h
    simp_rw [hsym (unitVec ℝ i), ← hsym _ (unitVec ℝ j)] at h
    simpa [unitVec, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      PiLp.single_apply, eq_comm] using h
  · intro φ L hφ
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div,
      abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    have hp := hφ.dist_le_mul (C (r t)) (r t)
    rw [Real.dist_eq, dist_eq_norm] at hp
    exact hp.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hnear (r t)) L.coe_nonneg)

/-- Uniform error in the Gaussian integrals of normalized Lipschitz tests. -/
def UniformGaussianRowError {d n : ℕ} (r : Fin n → Hilb ℝ d) (ε : ℝ) : Prop :=
  ∀ (φ : Hilb ℝ d → ℝ), LipschitzWith 1 φ → φ 0 = 0 →
    |(∑ t, φ (r t)) / (n : ℝ) - ∫ x, φ x ∂(stdGaussian (Hilb ℝ d))| < ε

theorem UniformGaussianRowError.map {d n : ℕ} {r : Fin n → Hilb ℝ d} {ε : ℝ}
    (h : UniformGaussianRowError r ε) (U : Hilb ℝ d ≃ₗᵢ[ℝ] Hilb ℝ d) :
    UniformGaussianRowError (U ∘ r) ε := by
  intro φ hφ hzero
  have hcomp : LipschitzWith 1 (φ ∘ U) := by
    simpa using hφ.comp U.isometry.lipschitzWith
  have hInt : (∫ x, φ (U x) ∂(stdGaussian (Hilb ℝ d))) =
      (∫ x, φ x ∂(stdGaussian (Hilb ℝ d))) := by
    rw [← integral_map U.continuous.measurable.aemeasurable
      hφ.continuous.aestronglyMeasurable, stdGaussian_map U]
  simpa only [Function.comp_apply, hInt] using h (φ ∘ U) hcomp (by simp [hzero])

/-- The empirical Gram correction changes the normalized Lipschitz sample
averages by a quantity tending uniformly to zero. -/
theorem ae_eventually_normalized_gaussian_rows {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → Hilb ℝ d}
    (hX : ∀ i, HasLaw (X i) (stdGaussian (Hilb ℝ d)) P) (hi : iIndepFun X P)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∃ C : Hilb ℝ d →ₗ[ℝ] Hilb ℝ d,
      (∀ i j : Fin d,
        (∑ t : Fin n, C (X t.val ω) i * C (X t.val ω) j) / (n : ℝ) =
          if i = j then 1 else 0) ∧
      UniformGaussianRowError (fun t : Fin n => C (X t.val ω)) ε := by
  let μ := stdGaussian (Hilb ℝ d)
  let B := (∫ x : Hilb ℝ d, ‖x‖ ∂μ) + ε / 2 + 1
  have hB : 0 < B := by
    have hM : 0 ≤ ∫ x : Hilb ℝ d, ‖x‖ ∂μ := integral_nonneg (fun _ => norm_nonneg _)
    dsimp [B]
    linarith
  let δ := min (1 / 2 : ℝ) (ε / (4 * B))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  filter_upwards [ae_empiricalRowGram_tendsto hX hi,
    ae_eventually_uniform_gaussian_rows hX hi (show 0 < ε / 2 by positivity)] with ω hGram hRows
  have hNorm := (hGram.sub (tendsto_const_nhds (x := (1 : Hilb ℝ d →L[ℝ] Hilb ℝ d)))).norm
  rw [sub_self, norm_zero] at hNorm
  filter_upwards [(tendsto_order.mp hNorm).2 δ hδ, hRows] with n hn hrow
  let r (t : Fin n) := X t.val ω
  have hraw : UniformGaussianRowError r (ε / 2) := by
    intro φ hlip hzero
    simp only [r, Fin.sum_univ_eq_sum_range (fun k => φ (X k ω))]
    exact hrow φ hlip hzero
  obtain ⟨C, hcov, hchange⟩ := exists_normalized_empirical_rows r
    (hn.le.trans (min_le_left _ _))
  refine ⟨C, hcov, ?_⟩
  intro φ hlip hzero
  have hR : (∑ t, ‖r t‖) / (n : ℝ) ≤ B := by
    have h := (abs_lt.mp (hraw norm lipschitzWith_one_norm norm_zero)).2
    dsimp only [B]
    linarith
  have hnear := hchange φ 1 hlip
  rw [NNReal.coe_one, one_mul] at hnear
  have hsmall : 2 * ‖empiricalRowGram r - 1‖ * ((∑ t, ‖r t‖) / (n : ℝ)) ≤ ε / 2 := by
    calc
      _ ≤ 2 * ‖empiricalRowGram r - 1‖ * B := mul_le_mul_of_nonneg_left hR (by positivity)
      _ ≤ 2 * (ε / (4 * B)) * B := by
        gcongr
        exact hn.le.trans (min_le_right _ _)
      _ = _ := by field_simp; ring
  have htri := abs_add_le ((∑ t, φ (C (r t))) / (n : ℝ) - (∑ t, φ (r t)) / (n : ℝ))
    ((∑ t, φ (r t)) / (n : ℝ) - ∫ x, φ x ∂μ)
  rw [sub_add_sub_cancel] at htri
  change |(∑ t, φ (C (r t))) / (n : ℝ) - ∫ x, φ x ∂μ| < ε
  linarith [hraw φ hlip hzero]

end ScalarPlusNuclear.Proofs
