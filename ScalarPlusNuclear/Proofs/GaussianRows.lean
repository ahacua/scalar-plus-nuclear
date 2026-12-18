import ScalarPlusNuclear.Proofs.GaussianRademacher
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.HasLawExists
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace ScalarPlusNuclear.Proofs

/-- The equal-weight average of a test function on a finite prefix of rows. -/
def gaussianRowPrefixAverage {E : Type} (rows : ℕ → E) (n : ℕ) (φ : E → ℝ) : ℝ :=
  (∑ j ∈ Finset.range n, φ (rows j)) / (n : ℝ)

private theorem tendsto_empirical_of_hasLaw {E Ω : Type} [MeasurableSpace E]
    [MeasurableSpace Ω] {μ : Measure E} {P : Measure Ω} {X : ℕ → Ω → E}
    (hX : ∀ i, HasLaw (X i) μ P) (hi : iIndepFun X P) {φ : E → ℝ}
    (hφ : Measurable φ) (hφint : Integrable φ μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => gaussianRowPrefixAverage (fun j => X j ω) n φ)
      atTop (𝓝 (∫ x, φ x ∂μ)) := by
  have h := strong_law_ae_real (fun i => φ ∘ X i) ((hX 0).integrable_comp hφint)
    (fun i j hij => (hi.indepFun hij).comp hφ hφ)
    (fun i => ((hX i).identDistrib (hX 0)).comp hφ)
  rw [(hX 0).integral_comp hφint.aestronglyMeasurable] at h
  exact h

private theorem gaussian_approx_simple (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : SimpleFunc (Hilb ℝ d) (Hilb ℝ d),
      Integrable s (stdGaussian (Hilb ℝ d)) ∧
      (∫ g : Hilb ℝ d, ‖g - s g‖ ∂stdGaussian (Hilb ℝ d)) < δ := by
  let μ := stdGaussian (Hilb ℝ d)
  have h := IsGaussian.memLp_id μ 1 (by simp)
  obtain ⟨s, hs, hsLp⟩ := h.exists_simpleFunc_eLpNorm_sub_lt (ε := ENNReal.ofReal δ)
    (by simp) (ENNReal.ofReal_pos.mpr hδ).ne'
  refine ⟨s, memLp_one_iff_integrable.mp hsLp, ?_⟩
  have hp := (ENNReal.toReal_lt_toReal (ne_top_of_lt hs) (by simp)).2 hs
  rw [ENNReal.toReal_ofReal hδ.le] at hp
  have heq : lpNorm (id - (s : Hilb ℝ d → Hilb ℝ d)) 1 μ =
      ∫ g : Hilb ℝ d, ‖g - s g‖ ∂μ :=
    lpNorm_one_eq_integral_norm (h.sub hsLp).aestronglyMeasurable
  have h' : lpNorm (id - (s : Hilb ℝ d → Hilb ℝ d)) 1 μ < δ := hp
  rwa [heq] at h'

private theorem gaussianAvg_abs_sub_le {E : Type} (rows : ℕ → E) (n : ℕ) (f g : E → ℝ) :
    |gaussianRowPrefixAverage rows n f - gaussianRowPrefixAverage rows n g| ≤
      gaussianRowPrefixAverage rows n (fun z => |f z - g z|) := by
  unfold gaussianRowPrefixAverage
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

private def rowAtom {E : Type} [MeasurableSpace E] [DecidableEq E] (s : SimpleFunc E E) (a x : E) : ℝ :=
  if s x = a then 1 else 0

private theorem rowAtom_measurable {E : Type} [DecidableEq E] [MeasurableSpace E]
    (s : SimpleFunc E E) (a : E) : Measurable (rowAtom s a) :=
  Measurable.ite (s.measurableSet_fiber a) measurable_const measurable_const

private theorem sum_rowAtom {E : Type} [DecidableEq E] [MeasurableSpace E]
    (s : SimpleFunc E E) (φ : E → ℝ) (x : E) :
    (∑ a ∈ s.range, φ a * rowAtom s a x) = φ (s x) := by
  simp [rowAtom, mul_ite]

/-- Almost surely the empirical Gaussian averages of all normalized
1-Lipschitz tests are eventually within the same prescribed tolerance. -/
theorem ae_eventually_uniform_gaussian_rows {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → Hilb ℝ d}
    (hX : ∀ i, HasLaw (X i) (stdGaussian (Hilb ℝ d)) P) (hi : iIndepFun X P)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ (φ : Hilb ℝ d → ℝ), LipschitzWith 1 φ → φ 0 = 0 →
      |gaussianRowPrefixAverage (fun j => X j ω) n φ -
        ∫ x, φ x ∂stdGaussian (Hilb ℝ d)| < ε := by
  classical
  let μ := stdGaussian (Hilb ℝ d)
  obtain ⟨s, hs, hclose⟩ := gaussian_approx_simple d (show 0 < ε / 3 by positivity)
  let D (g : Hilb ℝ d) := ‖g - s g‖
  let J := ∫ g, D g ∂μ
  have hid : Integrable (id : Hilb ℝ d → Hilb ℝ d) μ := IsGaussian.integrable_id
  have hDint : Integrable D μ := (hid.sub hs).norm
  have hDmeas : Measurable D := (measurable_id.sub s.measurable).norm
  have hAtomInt (a : Hilb ℝ d) : Integrable (rowAtom s a) μ := by
    apply Integrable.of_bound (rowAtom_measurable s a).aestronglyMeasurable 1
    exact ae_of_all _ (fun g => by dsimp [rowAtom]; split <;> norm_num)
  have hAtoms : ∀ᵐ ω ∂P, ∀ a : {a // a ∈ s.range},
      Tendsto (fun n => gaussianRowPrefixAverage (fun j => X j ω) n (rowAtom s a.1))
        atTop (𝓝 (∫ g, rowAtom s a.1 g ∂μ)) :=
    ae_all_iff.2 fun a => tendsto_empirical_of_hasLaw hX hi (rowAtom_measurable s a.1) (hAtomInt a.1)
  filter_upwards [tendsto_empirical_of_hasLaw hX hi hDmeas hDint, hAtoms]
    with ω hωD hωAtom
  let rows (j : ℕ) := X j ω
  let A := gaussianRowPrefixAverage rows
  let Δ (a : Hilb ℝ d) (n : ℕ) := A n (rowAtom s a) - ∫ g, rowAtom s a g ∂μ
  let M (n : ℕ) := ∑ a ∈ s.range, ‖a‖ * |Δ a n|
  let e (n : ℕ) := A n D + M n + J
  have hM : Tendsto M atTop (𝓝 0) := by
    have hlim (a : Hilb ℝ d) (ha : a ∈ s.range) : Tendsto (fun n => ‖a‖ * |Δ a n|) atTop (𝓝 0) := by
      have h := (hωAtom ⟨a, ha⟩).sub (tendsto_const_nhds (x := ∫ g, rowAtom s a g ∂μ))
      simpa only [Δ, A, rows, sub_self, abs_zero, mul_zero] using h.abs.const_mul ‖a‖
    simpa only [M, Finset.sum_const_zero] using tendsto_finsetSum s.range hlim
  have he : Tendsto e atTop (𝓝 (J + J)) := by
    simpa only [e, add_zero] using (hωD.add hM).add (tendsto_const_nhds (x := J))
  have hJ : J < ε / 3 := hclose
  filter_upwards [(tendsto_order.mp he).2 ε (by linarith)] with n he₁
  intro φ hφ hφ₀
  have hnorm (x : Hilb ℝ d) : ‖φ x‖ ≤ ‖x‖ := by
    simpa only [dist_eq_norm, hφ₀, sub_zero, NNReal.coe_one, one_mul] using hφ.dist_le_mul x 0
  have hnormD (x : Hilb ℝ d) : ‖φ x - φ (s x)‖ ≤ D x := by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hφ.dist_le_mul x (s x)
  have hφi : Integrable φ μ := hid.norm.mono' hφ.continuous.aestronglyMeasurable (ae_of_all _ hnorm)
  have hφs : Integrable (φ ∘ s) μ :=
    hs.norm.mono' (hφ.continuous.measurable.comp s.measurable).aestronglyMeasurable
      (ae_of_all _ (fun g => hnorm (s g)))
  have hdecomp : ∀ g, (φ ∘ s) g = ∑ a ∈ s.range, φ a * rowAtom s a g :=
    fun g => (sum_rowAtom s φ g).symm
  have hIntDecomp : (∫ g, (φ ∘ s) g ∂μ) = ∑ a ∈ s.range, φ a * (∫ g, rowAtom s a g ∂μ) := by
    simp_rw [hdecomp]
    rw [integral_finsetSum _ (fun a _ => (hAtomInt a).const_mul _)]
    simp only [integral_const_mul]
  have hAvgDecomp : A n (φ ∘ s) = ∑ a ∈ s.range, φ a * A n (rowAtom s a) := by
    dsimp only [A, gaussianRowPrefixAverage]
    simp_rw [hdecomp]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.mul_sum, mul_div_assoc]
  have h₁ : |A n φ - A n (φ ∘ s)| ≤ A n D := by
    apply (gaussianAvg_abs_sub_le rows n φ (φ ∘ s)).trans
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum fun j _ => by
      simpa only [Real.norm_eq_abs, Function.comp_apply] using hnormD (rows j)
  have h₂ : |A n (φ ∘ s) - ∫ g, (φ ∘ s) g ∂μ| ≤ M n := by
    rw [hAvgDecomp, hIntDecomp, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro a _
    rw [← mul_sub, abs_mul, ← Real.norm_eq_abs (φ a)]
    exact mul_le_mul_of_nonneg_right (hnorm a) (abs_nonneg _)
  have h₃ : |(∫ g, (φ ∘ s) g ∂μ) - ∫ g, φ g ∂μ| ≤ J := by
    rw [← integral_sub hφs hφi, ← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    refine integral_mono (hφs.sub hφi).norm hDint (fun g => ?_)
    simpa only [norm_sub_rev, Function.comp_apply] using hnormD g
  apply lt_of_le_of_lt _ he₁
  have h₄ := abs_add_le (A n φ - A n (φ ∘ s)) (A n (φ ∘ s) - ∫ g, φ g ∂μ)
  have h₅ := abs_add_le (A n (φ ∘ s) - ∫ g, (φ ∘ s) g ∂μ)
    ((∫ g, (φ ∘ s) g ∂μ) - ∫ g, φ g ∂μ)
  rw [sub_add_sub_cancel] at h₄ h₅
  change |A n φ - ∫ g, φ g ∂μ| ≤ A n D + M n + J
  linarith

/-- Arbitrarily long equal-weight Gaussian quadratures approximate every
normalized 1-Lipschitz test uniformly and also approximate the second moment. -/
theorem exists_approximate_gaussian_rows (d N₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (rows : ℕ → Hilb ℝ d), N₀ < n ∧
      (∀ (φ : Hilb ℝ d → ℝ), LipschitzWith 1 φ → φ 0 = 0 →
        |gaussianRowPrefixAverage rows n φ - ∫ x, φ x ∂stdGaussian (Hilb ℝ d)| < ε) ∧
      |gaussianRowPrefixAverage rows n (fun g => ‖g‖ ^ 2) -
        ∫ g : Hilb ℝ d, ‖g‖ ^ 2 ∂stdGaussian (Hilb ℝ d)| < ε := by
  let μ := stdGaussian (Hilb ℝ d)
  let Q (g : Hilb ℝ d) := ‖g‖ ^ 2
  have hQint : Integrable Q μ := IsGaussian.memLp_two_id.integrable_norm_pow (by norm_num)
  obtain ⟨Ω, _, P, X, _, hX, hi, hP⟩ := exists_iid ℕ μ
  have hQ := tendsto_empirical_of_hasLaw hX hi (by fun_prop : Measurable Q) hQint
  obtain ⟨ω, hωQ, hωU⟩ := (hQ.and (ae_eventually_uniform_gaussian_rows hX hi hε)).exists
  let rows (j : ℕ) := X j ω
  have hlim := (hωQ.sub (tendsto_const_nhds (x := ∫ g, Q g ∂μ))).abs
  simp only [sub_self, abs_zero] at hlim
  obtain ⟨n, hn, hU, hM⟩ := ((eventually_gt_atTop N₀).and
    (hωU.and ((tendsto_order.mp hlim).2 ε hε))).exists
  exact ⟨n, rows, hn, hU, hM⟩

/-- For an i.i.d. standard Gaussian sequence, all empirical second pairing
moments converge almost surely to the identity matrix entries. -/
theorem ae_gaussian_row_covariance {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Hilb ℝ d}
    (hX : ∀ i, HasLaw (X i) (stdGaussian (Hilb ℝ d)) P) (hi : iIndepFun X P) :
    ∀ᵐ ω ∂P, ∀ i j : Fin d,
      Tendsto (fun n => gaussianRowPrefixAverage (fun k => X k ω) n (fun g => g i * g j))
        atTop (𝓝 (if i = j then 1 else 0)) := by
  let μ := stdGaussian (Hilb ℝ d)
  have hLp (i : Fin d) : MemLp (fun g : Hilb ℝ d => g i) 2 μ :=
    IsGaussian.memLp_dual μ (EuclideanSpace.proj i) 2 (by simp)
  have hmean (i : Fin d) : (∫ g : Hilb ℝ d, g i ∂μ) = 0 :=
    integral_strongDual_stdGaussian (EuclideanSpace.proj i)
  have hInt (i j : Fin d) : (∫ g : Hilb ℝ d, g i * g j ∂μ) = if i = j then 1 else 0 := by
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    have hc := covarianceBilin_apply_eq_cov (μ := μ) IsGaussian.memLp_two_id (b i) (b j)
    rw [covarianceBilin_stdGaussian, innerSL_apply_apply] at hc
    simp only [b, EuclideanSpace.basisFun_inner] at hc
    rw [covariance_eq_sub (hLp i) (hLp j), hmean i, hmean j, mul_zero, sub_zero] at hc
    simp only [Pi.mul_apply] at hc
    rw [← hc]
    simpa only [b, EuclideanSpace.basisFun_inner] using (orthonormal_iff_ite.mp b.orthonormal) i j
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  rw [← hInt i j]
  exact tendsto_empirical_of_hasLaw hX hi (by fun_prop)
    ((hLp i).integrable_mul (hLp j))

/-- The empirical Gram matrices of an i.i.d. Gaussian sequence converge
almost surely to the identity in the finite-dimensional matrix topology. -/
theorem ae_gaussian_row_gram {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Hilb ℝ d}
    (hX : ∀ i, HasLaw (X i) (stdGaussian (Hilb ℝ d)) P) (hi : iIndepFun X P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (fun i j =>
      gaussianRowPrefixAverage (fun k => X k ω) n (fun g => g i * g j) :
        Matrix (Fin d) (Fin d) ℝ)) atTop (𝓝 (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  filter_upwards [ae_gaussian_row_covariance hX hi] with ω hω
  refine tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr fun j => ?_)
  rw [Matrix.one_apply]
  exact hω i j

end ScalarPlusNuclear.Proofs
