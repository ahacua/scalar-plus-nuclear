import ScalarPlusNuclear.Proofs.GaussianKashinProbability
import ScalarPlusNuclear.Proofs.MatrixEuclideanOperators
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace ScalarPlusNuclear.Proofs

theorem continuous_gaussianMatrixApply (n m : ℕ) :
    Continuous (fun A : EuclideanMatrix n m => gaussianMatrixApply A) := by
  have heq : (fun A : EuclideanMatrix n m => gaussianMatrixApply A) =
      fun A => ∑ p : Fin n × Fin m, A p • (EuclideanSpace.proj p.2).smulRight (unitVec ℝ p.1) := by
    funext A
    unfold gaussianMatrixApply
    apply Finset.sum_congr rfl
    intro p _
    ext x
    simp [smul_smul, mul_comm]
  rw [heq]
  fun_prop

theorem gaussianMatrixApply_norm_le_frobenius {n m : ℕ} (A : EuclideanMatrix n m) :
    ‖gaussianMatrixApply A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq A,
    EuclideanSpace.real_norm_sq_eq x, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [gaussianMatrixApply_eq_rowDot, gaussianRowDotMap_apply]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A (i,j)) (fun j => x j)

private theorem stdGaussian_coordinate_hasLaw {ι : Type*} [Fintype ι] (i : ι) :
    HasLaw (fun g : EuclideanSpace ℝ ι => g i) (gaussianReal 0 1) (stdGaussian _) := by
  classical
  refine ⟨(by fun_prop : Measurable (fun g : EuclideanSpace ℝ ι => g i)).aemeasurable, ?_⟩
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  change (Measure.pi (fun _ : ι => gaussianReal 0 1)).map (fun g => g i) = _
  simp [Measure.pi_map_eval]

theorem integral_stdGaussian_euclidean_norm_sq {ι : Type*} [Fintype ι] :
    (∫ A : EuclideanSpace ℝ ι, ‖A‖ ^ 2 ∂stdGaussian _) = Fintype.card ι := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at h
  have hstd : (∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1) = 1 := by simpa using h
  have hInt (i : ι) : Integrable (fun A : EuclideanSpace ℝ ι => (A i) ^ 2) (stdGaussian _) :=
    ((stdGaussian_coordinate_hasLaw i).memLp (memLp_id_gaussianReal 2)).integrable_sq
  rw [integral_finsetSum _ (fun i _ => hInt i)]
  have hmoment (i : ι) : (∫ A : EuclideanSpace ℝ ι, (A i) ^ 2 ∂stdGaussian _) = 1 :=
    ((stdGaussian_coordinate_hasLaw i).integral_comp
      (f := fun z : ℝ => z ^ 2) (by fun_prop)).trans hstd
  simp [hmoment, nsmul_eq_mul]

theorem gaussianMatrixApply_norm_memLp_two (n m : ℕ) :
    MemLp (fun A : EuclideanMatrix n m => ‖gaussianMatrixApply A‖) 2 (stdGaussian _) := by
  refine ((IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanMatrix n m))).norm).mono'
    (continuous_gaussianMatrixApply n m).norm.aestronglyMeasurable (ae_of_all _ fun A => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact gaussianMatrixApply_norm_le_frobenius A

/-- The contribution of the upper operator-norm tail is exponentially small
even after weighting by the operator norm. -/
theorem gaussianMatrix_opNorm_tail_mean_le {n m : ℕ} (hmn : m ≤ n) :
    (∫ A : EuclideanMatrix n m in {A | 12 * Real.sqrt n < ‖gaussianMatrixApply A‖},
      ‖gaussianMatrixApply A‖ ∂stdGaussian _) ≤ (n : ℝ) * (1 / 4 : ℝ) ^ n := by
  let μ := stdGaussian (EuclideanMatrix n m)
  let f (A : EuclideanMatrix n m) := ‖gaussianMatrixApply A‖
  let P := {A : EuclideanMatrix n m | 12 * Real.sqrt n < f A}
  let b := P.indicator (fun _ => (1 : ℝ))
  have hP : MeasurableSet P := measurableSet_lt measurable_const
    (continuous_gaussianMatrixApply n m).norm.measurable
  have hf : MemLp f 2 μ := gaussianMatrixApply_norm_memLp_two n m
  have hb : MemLp b 2 μ := (memLp_const (1 : ℝ)).indicator hP.nullMeasurableSet
  have hb₀ (A) : 0 ≤ b A := by by_cases h : A ∈ P <;> simp [b, h]
  have hbInt : (∫ A, b A ^ (2 : ℝ) ∂μ) = μ.real P := by
    have h : (fun A => b A ^ (2 : ℝ)) = b := by funext A; by_cases h : A ∈ P <;> simp [b, h]
    rw [h]
    change (∫ A, P.indicator (fun _ => (1 : ℝ)) A ∂μ) = _
    rw [integral_indicator hP, setIntegral_const, smul_eq_mul, mul_one]
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun A => norm_nonneg (gaussianMatrixApply A)) (ae_of_all _ hb₀)
    (by simpa using hf) (by simpa using hb)
  have hf2 : (∫ A, f A ^ 2 ∂μ) ≤ (n : ℝ) * m := by
    have hc : (Fintype.card (Fin n × Fin m) : ℝ) = (n : ℝ) * m := by simp
    rw [← hc, ← integral_stdGaussian_euclidean_norm_sq]
    exact integral_mono hf.integrable_sq (IsGaussian.memLp_two_id (μ := μ)).norm.integrable_sq
      fun A => pow_le_pow_left₀ (norm_nonneg _) (gaussianMatrixApply_norm_le_frobenius A) 2
  have hp : μ.real P ≤ (1 / 16 : ℝ) ^ n := by
    have h := ENNReal.toReal_mono (by simp) (gaussianMatrix_opNorm_upper_tail hmn)
    simpa [measureReal_def, μ, P, f, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (1 / 16) ^ n)] using h
  have hpow : Real.sqrt ((1 / 16 : ℝ) ^ n) = (1 / 4 : ℝ) ^ n := by
    rw [show (1 / 16 : ℝ) ^ n = ((1 / 4 : ℝ) ^ n) ^ 2 by
      rw [← pow_mul, Nat.mul_comm n 2, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]
  have hsqrt : Real.sqrt ((n : ℝ) * m) ≤ n := by
    exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmn) (Nat.cast_nonneg n)⟩
  change (∫ A in P, f A ∂μ) ≤ _
  rw [← integral_indicator hP]
  have heq : P.indicator f = fun A => f A * b A := by
    funext A
    by_cases h : A ∈ P <;> simp [b, h]
  rw [heq]
  calc
    _ ≤ Real.sqrt (∫ A, f A ^ 2 ∂μ) * Real.sqrt (μ.real P) := by
      rw [← hbInt]
      simpa only [Real.sqrt_eq_rpow, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast] using hHolder
    _ ≤ _ := by
      rw [← hpow]
      exact mul_le_mul ((Real.sqrt_le_sqrt hf2).trans hsqrt) (Real.sqrt_le_sqrt hp)
        (Real.sqrt_nonneg _) (Nat.cast_nonneg _)

theorem tendsto_gaussianMatrix_opNorm_tail_mean (m : ℕ → ℕ) (hm : ∀ n, m n ≤ n) :
    Tendsto (fun n : ℕ =>
      ∫ A : EuclideanMatrix n (m n) in {A | 12 * Real.sqrt n < ‖gaussianMatrixApply A‖},
        ‖gaussianMatrixApply A‖ ∂stdGaussian _) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_self_mul_const_pow_of_lt_one (by norm_num) (by norm_num))
    (fun n => ?_) (fun n => gaussianMatrix_opNorm_tail_mean_le (hm n))
  exact integral_nonneg fun A => norm_nonneg (gaussianMatrixApply A)

theorem gaussianMatrix_opNorm_mean_le {n m : ℕ} (hn : 0 < n) (hmn : m ≤ n) :
    (∫ A : EuclideanMatrix n m, ‖gaussianMatrixApply A‖ ∂stdGaussian _) ≤ 13 * Real.sqrt n := by
  let μ := stdGaussian (EuclideanMatrix n m)
  let f (A : EuclideanMatrix n m) := ‖gaussianMatrixApply A‖
  let K := 12 * Real.sqrt (n : ℝ)
  let P := {A : EuclideanMatrix n m | K < f A}
  have hP : MeasurableSet P := measurableSet_lt measurable_const
    (continuous_gaussianMatrixApply n m).norm.measurable
  have hf : Integrable f μ := (gaussianMatrixApply_norm_memLp_two n m).integrable (by norm_num)
  have hcom : (∫ A in Pᶜ, f A ∂μ) ≤ K := by
    have h := setIntegral_mono_on hf.integrableOn (integrable_const K).integrableOn hP.compl
      (fun A hA => le_of_not_gt hA)
    refine h.trans ?_
    rw [setIntegral_const, smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) measureReal_le_one
  have hpow : (n : ℝ) * (1 / 4 : ℝ) ^ n ≤ 1 := by
    have hN : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast n.lt_two_pow_self.le
    calc
      _ ≤ (2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n := mul_le_mul_of_nonneg_right hN (by positivity)
      _ ≤ 1 := by rw [← mul_pow]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hN : 1 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  change (∫ A, f A ∂μ) ≤ _
  rw [← integral_add_compl hP hf]
  have htail := gaussianMatrix_opNorm_tail_mean_le hmn
  change (∫ A in P, f A ∂μ) ≤ _ at htail
  dsimp [K] at hcom
  linarith

theorem integral_gaussianMatrix_opNorm_shift_posPart_le {n m : ℕ} (hmn : m ≤ n)
    {u a : ℝ} (hu : 0 ≤ u) (ha : u * (12 * Real.sqrt (n : ℝ)) ≤ a) :
    (∫ A : EuclideanMatrix n m, max 0 (u * ‖gaussianMatrixApply A‖ - a) ∂stdGaussian _) ≤
      u * ((n : ℝ) * (1 / 4 : ℝ) ^ n) := by
  let μ := stdGaussian (EuclideanMatrix n m)
  let f (A : EuclideanMatrix n m) := ‖gaussianMatrixApply A‖
  let P := {A : EuclideanMatrix n m | 12 * Real.sqrt n < f A}
  have hP : MeasurableSet P := measurableSet_lt measurable_const
    (continuous_gaussianMatrixApply n m).norm.measurable
  have hf : Integrable f μ := (gaussianMatrixApply_norm_memLp_two n m).integrable (by norm_num)
  have hEnv : Integrable (fun A => u * P.indicator f A) μ := (hf.indicator hP).const_mul u
  have ha₀ : 0 ≤ a := (show 0 ≤ u * (12 * Real.sqrt (n : ℝ)) by positivity).trans ha
  have hDom (A : EuclideanMatrix n m) : max 0 (u * f A - a) ≤ u * P.indicator f A := by
    by_cases hA : A ∈ P
    · rw [Set.indicator_of_mem hA]
      exact max_le (mul_nonneg hu (norm_nonneg _)) (sub_le_self _ ha₀)
    · rw [Set.indicator_of_notMem hA, mul_zero]
      exact max_le le_rfl (sub_nonpos.mpr ((mul_le_mul_of_nonneg_left (le_of_not_gt hA) hu).trans ha))
  have hMeas : AEStronglyMeasurable (fun A => max 0 (u * f A - a)) μ := by
    exact (continuous_const.max ((continuous_const.mul (continuous_gaussianMatrixApply n m).norm).sub
      continuous_const)).aestronglyMeasurable
  have hInt : Integrable (fun A => max 0 (u * f A - a)) μ := hEnv.mono' hMeas (ae_of_all _ fun A => by
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact hDom A)
  calc
    _ ≤ ∫ A, u * P.indicator f A ∂μ := integral_mono hInt hEnv hDom
    _ ≤ _ := by
      rw [integral_const_mul, integral_indicator hP]
      exact mul_le_mul_of_nonneg_left (gaussianMatrix_opNorm_tail_mean_le hmn) hu

end ScalarPlusNuclear.Proofs
