import ScalarPlusNuclear.Proofs.SparseMatrixPairing
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace ProbabilityTheory Topology

namespace ScalarPlusNuclear.Proofs

def standardGaussianEvenMoment (k : ℕ) : ℝ :=
  ∫ z : ℝ, z ^ (2 * k) ∂gaussianReal 0 1

theorem standardGaussianEvenMoment_nonneg (k : ℕ) : 0 ≤ standardGaussianEvenMoment k :=
  integral_nonneg fun z => by rw [mul_comm, pow_mul]; exact sq_nonneg _

private theorem integral_gaussianReal_even_pow (v : NNReal) (k : ℕ) :
    (∫ z : ℝ, z ^ (2 * k) ∂gaussianReal 0 v) = (v : ℝ) ^ k * standardGaussianEvenMoment k := by
  have hm : (gaussianReal 0 1).map (Real.sqrt (v : ℝ) * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    exact Real.sq_sqrt v.coe_nonneg
  rw [← hm, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [mul_pow, pow_mul (Real.sqrt (v : ℝ)) 2 k, Real.sq_sqrt v.coe_nonneg,
    integral_const_mul, standardGaussianEvenMoment]

private theorem integral_HasLaw_gaussianReal_even_pow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {v : NNReal} (hX : HasLaw X (gaussianReal 0 v) μ) (k : ℕ) :
    (∫ ω, X ω ^ (2 * k) ∂μ) = (v : ℝ) ^ k * standardGaussianEvenMoment k := by
  rw [show (fun ω => X ω ^ (2 * k)) = (fun z : ℝ => z ^ (2 * k)) ∘ X from rfl,
    hX.integral_comp (by fun_prop), integral_gaussianReal_even_pow]

private theorem hasLaw_gaussianReal_pow_four_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {v : NNReal} (hX : HasLaw X (gaussianReal 0 v) μ) :
    MemLp (fun ω => X ω ^ 4) 2 μ := by
  have hx : MemLp X 8 μ := hX.memLp (memLp_id_gaussianReal 8)
  have h' : MemLp (fun ω => ‖X ω‖ ^ (4 : ℝ)) (2 : ENNReal) μ := by
    have hh := (memLp_norm_rpow_iff (q := 4) hx.aestronglyMeasurable (by norm_num)
      (by simp)).2 hx
    have hdiv : (8 : ENNReal) / 4 = 2 := by
      calc
        _ = ((8 / 4 : NNReal) : ENNReal) := by rw [ENNReal.coe_div (by norm_num)]; norm_num
        _ = ((2 : NNReal) : ENNReal) := by
          congr 1
          apply Subtype.ext
          norm_num [NNReal.coe_div]
        _ = _ := by norm_num
    simpa only [hdiv, ENNReal.toReal_ofNat] using hh
  have hpow (x : ℝ) : |x| ^ (4 : ℕ) = x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]
  simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_eq_abs, hpow] using h'

private theorem integral_sqrt_le_sqrt_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hn : ∀ x, 0 ≤ f x) :
    Integrable (fun x => Real.sqrt (f x)) μ ∧
    (∫ x, Real.sqrt (f x) ∂μ) ≤ Real.sqrt (∫ x, f x ∂μ) := by
  have hs : Integrable (fun x => Real.sqrt (f x)) μ := by
    apply (hf.add (integrable_const (1 : ℝ))).mono'
      (Real.continuous_sqrt.measurable.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    change ‖Real.sqrt (f x)‖ ≤ f x + 1
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h := Real.sq_sqrt (hn x)
    change Real.sqrt (f x) ≤ f x + 1
    nlinarith [sq_nonneg (Real.sqrt (f x) - 1)]
  refine ⟨hs, Real.strictConcaveOn_sqrt.concaveOn.le_map_integral
    Real.continuous_sqrt.continuousOn isClosed_Ici (ae_of_all _ hn) hf hs⟩

private theorem gaussian_fourth_sample_mean_deviation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} {v : NNReal} (hX : ∀ i, HasLaw (X i) (gaussianReal 0 v) μ)
    (hi : iIndepFun X μ) :
    let A (ω : Ω) := (∑ i, X i ω ^ 4) / (n : ℝ)
    let K := (v : ℝ) ^ 2 * standardGaussianEvenMoment 2
    Integrable (fun ω => |A ω - K|) μ ∧
    (∫ ω, |A ω - K| ∂μ) ≤ Real.sqrt (standardGaussianEvenMoment 4 * (v : ℝ) ^ 4 / (n : ℝ)) := by
  dsimp only
  let Z (i : Fin n) (ω : Ω) := X i ω ^ 4
  let S := ∑ i, Z i
  let A (ω : Ω) := (n : ℝ)⁻¹ * S ω
  let K := (v : ℝ) ^ 2 * standardGaussianEvenMoment 2
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hZ (i : Fin n) : MemLp (Z i) 2 μ := hasLaw_gaussianReal_pow_four_memLp_two (hX i)
  have hS : MemLp S 2 μ := by
    change MemLp (fun a => (∑ i, Z i) a) 2 μ
    simp_rw [Finset.sum_apply]
    exact memLp_finsetSum Finset.univ (fun i _ => hZ i)
  have hA : MemLp A 2 μ := hS.const_mul _
  have hmean : (∫ ω, A ω ∂μ) = K := by
    rw [show (fun ω => A ω) = fun ω => (n : ℝ)⁻¹ * ∑ i, Z i ω by ext ω; simp [A, S],
      integral_const_mul, integral_finsetSum _ (fun i _ => (hZ i).integrable (by norm_num))]
    have hg (i : Fin n) : (∫ ω, Z i ω ∂μ) = K :=
      integral_HasLaw_gaussianReal_even_pow (hX i) 2
    simp only [hg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul]
  have hvar : variance A μ ≤ standardGaussianEvenMoment 4 * (v : ℝ) ^ 4 / (n : ℝ) := by
    rw [show A = (fun ω => (n : ℝ)⁻¹ * S ω) from rfl, variance_const_mul]
    have hvarSum : variance S μ = ∑ i, variance (Z i) μ := by
      refine IndepFun.variance_sum (fun i _ => hZ i) (fun i _ j _ hij => ?_)
      exact (hi.indepFun hij).comp (by fun_prop : Measurable (fun z : ℝ => z ^ 4))
        (by fun_prop : Measurable (fun z : ℝ => z ^ 4))
    rw [hvarSum]
    calc
      _ ≤ ((n : ℝ)⁻¹) ^ 2 * ∑ _ : Fin n, (v : ℝ) ^ 4 * standardGaussianEvenMoment 4 := by
        gcongr with i
        calc
          _ ≤ ∫ ω, Z i ω ^ 2 ∂μ := variance_le_expectation_sq (hZ i).aestronglyMeasurable
          _ = _ := by simpa [Z, ← pow_mul] using integral_HasLaw_gaussianReal_even_pow (hX i) 4
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  field_simp
  have hInt : Integrable (fun ω => |A ω - K|) μ :=
    ((hA.integrable (by norm_num)).sub (integrable_const K)).abs
  have hSq : Integrable (fun ω => (A ω - K) ^ 2) μ :=
    (hA.sub (memLp_const K)).integrable_sq
  have hSqrt := integral_sqrt_le_sqrt_integral hSq (fun x => sq_nonneg _)
  simp only [Real.sqrt_sq_eq_abs] at hSqrt
  have hAdef (ω : Ω) : A ω = (∑ i, X i ω ^ 4) / (n : ℝ) := by simp [A, S, Z, div_eq_inv_mul]
  simp_rw [← hAdef]
  exact ⟨hInt, hSqrt.2.trans (Real.sqrt_le_sqrt (by
    simpa only [variance_eq_integral hA.aemeasurable, hmean] using hvar))⟩

def sparseGaussianWidth {n m : ℕ} (s : ℕ) (Y : EuclideanMatrix n m) : ℝ :=
  Real.sqrt (Real.sqrt (s : ℝ) * ∑ j : Fin m, Real.sqrt (∑ i : Fin n, Y (i,j) ^ 4)) /
    Real.sqrt (n : ℝ)

theorem sparseGaussianWidth_nonneg {n m : ℕ} (s : ℕ) (Y : EuclideanMatrix n m) :
    0 ≤ sparseGaussianWidth s Y := by
  unfold sparseGaussianWidth
  positivity

theorem sparseGaussianWidth_pairing_le {n m s : ℕ} (Y E : EuclideanMatrix n m)
    (hs : ∀ j : Fin m, (Finset.univ.filter (fun i => E (i,j) ≠ 0)).card ≤ s) :
    |⟪Y, E⟫_ℝ| / Real.sqrt (n : ℝ) ≤ ‖E‖ * sparseGaussianWidth s Y := by
  rw [sparseGaussianWidth, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (sparse_matrix_inner_le_of_column_card Y E hs) (by positivity)

private theorem sqrt_add_upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
  rw [Real.sq_sqrt (add_nonneg hx hy)]
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy,
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

private theorem sqrt_sum_upper {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs (j : ι) (hj : j ∈ s) : 0 ≤ f j := hf j (Finset.mem_insert_of_mem hj)
    exact (sqrt_add_upper (hf i (Finset.mem_insert_self _ _)) (Finset.sum_nonneg hs)).trans
      (add_le_add le_rfl (ih hs))

private theorem sparseGaussianWidth_eq_mean {n m : ℕ} (hn : 0 < n) (s : ℕ)
    (Y : EuclideanMatrix n m) : sparseGaussianWidth s Y =
    Real.sqrt (Real.sqrt ((s : ℝ) / n) *
      ∑ j : Fin m, Real.sqrt ((∑ i : Fin n, Y (i,j) ^ 4) / (n : ℝ))) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [sparseGaussianWidth, ← Real.sqrt_div (by positivity), Real.sqrt_div (Nat.cast_nonneg s)]
  congr 1
  simp_rw [Real.sqrt_div' _ hn'.le, ← Finset.sum_div]
  rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt hn'.le]

/-- The deterministic contribution to the comparator width, at its fourth moments. -/
def sparseGaussianThreshold {m : ℕ} (n s : ℕ) (v : Fin m → NNReal) : ℝ :=
  Real.sqrt (Real.sqrt ((s : ℝ) / n) * Real.sqrt (standardGaussianEvenMoment 2) *
    ∑ j, (v j : ℝ))

/-- Once the fourth moments are accounted for, the width of column-sparse matrices
has vanishing mean excess for each fixed number of columns. Only independence
between the entries of each column is used. -/
theorem integral_sparseGaussianWidth_posPart_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n m s : ℕ} (hn : 0 < n)
    {Y : Ω → EuclideanMatrix n m} (v : Fin m → NNReal)
    (hY : ∀ i j, HasLaw (fun ω => Y ω (i,j)) (gaussianReal 0 (v j)) μ)
    (hi : ∀ j, iIndepFun (fun i ω => Y ω (i,j)) μ) :
    Integrable (fun ω => max 0 (sparseGaussianWidth s (Y ω) - sparseGaussianThreshold n s v)) μ ∧
    (∫ ω, max 0 (sparseGaussianWidth s (Y ω) - sparseGaussianThreshold n s v) ∂μ) ≤
      Real.sqrt (Real.sqrt ((s : ℝ) / n)) * ∑ j : Fin m,
        Real.sqrt (Real.sqrt (Real.sqrt (standardGaussianEvenMoment 4 * (v j : ℝ) ^ 4 / (n : ℝ)))) := by
  let A (j : Fin m) (ω : Ω) := (∑ i : Fin n, Y ω (i,j) ^ 4) / (n : ℝ)
  let K (j : Fin m) := (v j : ℝ) ^ 2 * standardGaussianEvenMoment 2
  let ε (j : Fin m) := standardGaussianEvenMoment 4 * (v j : ℝ) ^ 4 / (n : ℝ)
  let d := Real.sqrt ((s : ℝ) / n)
  let H (j : Fin m) (ω : Ω) := Real.sqrt (Real.sqrt |A j ω - K j|)
  have hA₀ (j : Fin m) (ω : Ω) : 0 ≤ A j ω := by dsimp [A]; positivity
  have hK₀ := standardGaussianEvenMoment_nonneg 2
  have hK (j : Fin m) : 0 ≤ K j := by dsimp [K]; positivity
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hdecay (j : Fin m) : Integrable (H j) μ ∧
      (∫ ω, H j ω ∂μ) ≤ Real.sqrt (Real.sqrt (Real.sqrt (ε j))) := by
    have h := gaussian_fourth_sample_mean_deviation hn (fun i => hY i j) (hi j)
    change Integrable (fun ω => |A j ω - K j|) μ ∧ _ ≤ Real.sqrt (ε j) at h
    have h₁ := integral_sqrt_le_sqrt_integral h.1 (fun ω => abs_nonneg (A j ω - K j))
    have h₂ := integral_sqrt_le_sqrt_integral h₁.1 (fun ω => Real.sqrt_nonneg |A j ω - K j|)
    exact ⟨h₂.1, h₂.2.trans (Real.sqrt_le_sqrt (h₁.2.trans (Real.sqrt_le_sqrt h.2)))⟩
  have hthreshold : sparseGaussianThreshold n s v = Real.sqrt (d * ∑ j, Real.sqrt (K j)) := by
    simp only [sparseGaussianThreshold, K, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (NNReal.coe_nonneg _), ← Finset.sum_mul, d]
    congr 1
    ring
  have hpoint (ω : Ω) : max 0 (sparseGaussianWidth s (Y ω) - sparseGaussianThreshold n s v) ≤
      Real.sqrt d * ∑ j, H j ω := by
    have hsum : (∑ j, Real.sqrt (A j ω)) ≤
        (∑ j, Real.sqrt (K j)) + ∑ j, Real.sqrt |A j ω - K j| := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      exact (Real.sqrt_le_sqrt (show A j ω ≤ K j + |A j ω - K j| by
        linarith [le_abs_self (A j ω - K j)])).trans (sqrt_add_upper (hK j) (abs_nonneg _))
    rw [max_le_iff, sub_le_iff_le_add, sparseGaussianWidth_eq_mean hn, hthreshold]
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ Real.sqrt (d * ((∑ j, Real.sqrt (K j)) + ∑ j, Real.sqrt |A j ω - K j|)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum hd)
      _ ≤ Real.sqrt (d * ∑ j, Real.sqrt (K j)) +
          Real.sqrt (d * ∑ j, Real.sqrt |A j ω - K j|) := by
        rw [mul_add]
        exact sqrt_add_upper (by positivity) (by positivity)
      _ ≤ _ := by
        rw [Real.sqrt_mul hd (∑ j, Real.sqrt |A j ω - K j|), add_comm (Real.sqrt d * ∑ j, H j ω)]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (sqrt_sum_upper Finset.univ (fun j => Real.sqrt |A j ω - K j|)
            (fun j _ => Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _))
  have hXm (i : Fin n) (j : Fin m) : AEMeasurable (fun ω => Y ω (i,j)) μ := (hY i j).aemeasurable
  have hmeas : AEMeasurable (fun ω => max 0 (sparseGaussianWidth s (Y ω) -
      sparseGaussianThreshold n s v)) μ := by
    simp_rw [sparseGaussianWidth]
    fun_prop
  have hInt : Integrable (fun ω => Real.sqrt d * ∑ j, H j ω) μ :=
    (integrable_finsetSum Finset.univ (fun j _ => (hdecay j).1)).const_mul _
  have hWidth : Integrable (fun ω => max 0 (sparseGaussianWidth s (Y ω) -
      sparseGaussianThreshold n s v)) μ := by
    exact hInt.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact hpoint ω)
  refine ⟨hWidth, (integral_mono hWidth hInt hpoint).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => (hdecay j).1)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (hdecay j).2) (Real.sqrt_nonneg d)

theorem sparseGaussianThreshold_le {n m s : ℕ} {δ C : ℝ} (v : Fin m → NNReal)
    (hs : (s : ℝ) / n ≤ δ) (hv : (∑ j, (v j : ℝ)) ≤ C) :
    sparseGaussianThreshold n s v ≤ Real.sqrt (Real.sqrt δ *
      Real.sqrt (standardGaussianEvenMoment 2) * C) := by
  unfold sparseGaussianThreshold
  gcongr

theorem sparseGaussianWidth_excess_bound_le {n m s : ℕ} {δ C : ℝ} (v : Fin m → NNReal)
    (hs : (s : ℝ) / n ≤ δ) (hv : (∑ j, (v j : ℝ)) ≤ C) :
    Real.sqrt (Real.sqrt ((s : ℝ) / n)) * ∑ j : Fin m,
        Real.sqrt (Real.sqrt (Real.sqrt (standardGaussianEvenMoment 4 * (v j : ℝ) ^ 4 / (n : ℝ)))) ≤
      Real.sqrt (Real.sqrt δ) * (m : ℝ) *
        Real.sqrt (Real.sqrt (Real.sqrt (standardGaussianEvenMoment 4 * C ^ 4 / (n : ℝ)))) := by
  have hC (j : Fin m) : (v j : ℝ) ≤ C := by
    exact (Finset.single_le_sum (fun i _ => (v i).coe_nonneg) (Finset.mem_univ j)).trans hv
  have hK := standardGaussianEvenMoment_nonneg 4
  have hsum (x : ℝ) : (m : ℝ) * x = ∑ _ : Fin m, x := by simp [nsmul_eq_mul]
  rw [mul_assoc, hsum]
  gcongr with j
  exact hC j

theorem tendsto_sparseGaussianWidth_excess_bound (m : ℕ) (δ C : ℝ) :
    Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt δ) * (m : ℝ) *
      Real.sqrt (Real.sqrt (Real.sqrt (standardGaussianEvenMoment 4 * C ^ 4 / (n : ℝ))))) atTop (𝓝 0) := by
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hQuot : Tendsto (fun n : ℕ => standardGaussianEvenMoment 4 * C ^ 4 / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hInv.const_mul (standardGaussianEvenMoment 4 * C ^ 4)
  have hRoot {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun n => Real.sqrt (f n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hf
  simpa using (hRoot (hRoot (hRoot hQuot))).const_mul (Real.sqrt (Real.sqrt δ) * (m : ℝ))

end ScalarPlusNuclear.Proofs
