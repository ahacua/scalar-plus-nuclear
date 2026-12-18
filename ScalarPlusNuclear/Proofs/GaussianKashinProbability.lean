import ScalarPlusNuclear.Proofs.GaussianKashinNet
import ScalarPlusNuclear.Proofs.GaussianNormTail
import ScalarPlusNuclear.Proofs.BallNetVolume

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set
open scoped BigOperators ENNReal

namespace ScalarPlusNuclear.Proofs

private theorem gaussian_bad_net {n m : ℕ} (s : Finset (Hilb ℝ m))
    (S : Hilb ℝ n → Prop) (hS : MeasurableSet {v | S v})
    (hs : ∀ u ∈ s, ‖u‖ = 1) {b : ℝ} (_hb : 0 ≤ b)
    (h : stdGaussian (Hilb ℝ n) {v | S v} ≤ ENNReal.ofReal b) :
    stdGaussian (EuclideanSpace ℝ (Fin n × Fin m)) {A | ∃ u ∈ s, S (gaussianMatrixApply A u)} ≤
      ENNReal.ofReal ((s.card : ℝ) * b) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n × Fin m))
  let B (u : Hilb ℝ m) : Set (EuclideanSpace ℝ (Fin n × Fin m)) :=
    (gaussianRowDotMap u) ⁻¹' {v | S v}
  have hB (u) (hu : u ∈ s) : μ (B u) ≤ ENNReal.ofReal b := by
    change μ ((gaussianRowDotMap u) ⁻¹' {v | S v}) ≤ _
    rw [← Measure.map_apply (gaussianRowDotMap u).continuous.measurable hS]
    change (stdGaussian _).map (gaussianRowDotMap u) {v | S v} ≤ _
    rwa [stdGaussian_map_rowDot u (hs u hu)]
  have hset : {A | ∃ u ∈ s, S (gaussianMatrixApply A u)} = ⋃ u ∈ s, B u := by
    ext A
    simp [B, gaussianMatrixApply_eq_rowDot]
  rw [hset]
  calc
    μ (⋃ u ∈ s, B u) ≤ ∑ u ∈ s, μ (B u) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ s, ENNReal.ofReal b := Finset.sum_le_sum hB
    _ = _ := by rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        Finset.sum_const, nsmul_eq_mul]

theorem gaussianMatrix_opNorm_upper_tail {n m : ℕ} (hmn : m ≤ n) :
    stdGaussian (EuclideanSpace ℝ (Fin n × Fin m))
      {A | 12 * Real.sqrt n < ‖gaussianMatrixApply A‖} ≤ ENNReal.ofReal ((1 / 16 : ℝ) ^ n) := by
  let U := sphere (0 : Hilb ℝ m) 1
  obtain ⟨s, hs, hcover, hcard⟩ := exists_finite_ball_net U sphere_subset_closedBall
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hu (x) (hx : x ∈ s) : ‖x‖ = 1 := by simpa [U, mem_sphere] using hs hx
  have hsub : {A : EuclideanSpace ℝ (Fin n × Fin m) | 12 * Real.sqrt n < ‖gaussianMatrixApply A‖} ⊆
      {A | ∃ u ∈ s, 6 * Real.sqrt n < ‖gaussianMatrixApply A u‖} := by
    intro A hA
    by_contra! h
    have hbound := opNorm_le_two_of_net (gaussianMatrixApply A) s
      (fun x hx => hcover x (by simpa [U, mem_sphere] using hx))
      (show 0 ≤ 6 * Real.sqrt (n : ℝ) by positivity)
      (fun y hy => le_of_not_gt (fun h' => h ⟨y, hy, h'⟩))
    change 12 * Real.sqrt n < ‖gaussianMatrixApply A‖ at hA
    linarith
  refine (measure_mono hsub).trans ((gaussian_bad_net s _
    (measurableSet_lt measurable_const continuous_norm.measurable) hu (by positivity)
      (stdGaussian_norm_upper_tail n)).trans (ENNReal.ofReal_le_ofReal ?_))
  have hcard' : (s.card : ℝ) ≤ (5 : ℝ) ^ m := by
    norm_num [finrank_euclideanSpace_fin] at hcard
    exact hcard
  calc
    _ ≤ (5 : ℝ) ^ m * (1 / 256 : ℝ) ^ n := mul_le_mul_of_nonneg_right hcard' (by positivity)
    _ ≤ (5 : ℝ) ^ n * (1 / 256 : ℝ) ^ n := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hmn) (by positivity)
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- Quantitative Kashin estimate for rectangular Gaussian arrays with
at most two thirds as many columns as rows. -/
theorem gaussianMatrix_kashin_rank_bad_probability {n m : ℕ} (hn : 0 < n) (hmn : 3 * m ≤ 2 * n) :
    stdGaussian (EuclideanSpace ℝ (Fin n × Fin m))
      {A | ¬ (Function.Injective (gaussianMatrixApply A) ∧
        ‖gaussianMatrixApply A‖ ≤ 12 * Real.sqrt n ∧
        ∀ x, (1 / 2 ^ (30 : ℕ) : ℝ) / 24 *
          Real.sqrt (meanPair (WithLp.ofLp (gaussianMatrixApply A x))
            (WithLp.ofLp (gaussianMatrixApply A x))) ≤
            meanL1 (WithLp.ofLp (gaussianMatrixApply A x)))} ≤
      ENNReal.ofReal ((1 / 16 : ℝ) ^ n + (1 / 8 : ℝ) ^ n) := by
  classical
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n × Fin m))
  let t : ℝ := 1 / 2 ^ (30 : ℕ)
  have ht : 0 < t := by positivity
  let U := sphere (0 : Hilb ℝ m) 1
  obtain ⟨s, hs, hscover, hscard⟩ := exists_finite_ball_net U sphere_subset_closedBall
    (show (0 : ℝ) < 1/2 by norm_num)
  obtain ⟨r, hr, hrcover, hrcard⟩ := exists_finite_ball_net U sphere_subset_closedBall
    (show (0 : ℝ) < t/24 by positivity)
  have hsunit (x) (hx : x ∈ s) : ‖x‖ = 1 := by simpa [U, mem_sphere] using hs hx
  have hrunit (x) (hx : x ∈ r) : ‖x‖ = 1 := by simpa [U, mem_sphere] using hr hx
  let A₁ : Set (EuclideanSpace ℝ (Fin n × Fin m)) :=
    {A | ∃ u ∈ s, 6 * Real.sqrt n < ‖gaussianMatrixApply A u‖}
  let A₂ : Set (EuclideanSpace ℝ (Fin n × Fin m)) :=
    {A | ∃ u ∈ r, meanL1 (WithLp.ofLp (gaussianMatrixApply A u)) ≤ t}
  have h₁ : μ A₁ ≤ ENNReal.ofReal ((1 / 16 : ℝ) ^ n) := by
    have h := gaussian_bad_net s (fun z => 6 * Real.sqrt n < ‖z‖)
      (measurableSet_lt measurable_const continuous_norm.measurable) hsunit
      (by positivity) (stdGaussian_norm_upper_tail n)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcard : (s.card : ℝ) ≤ (5 : ℝ) ^ m := by
      norm_num [finrank_euclideanSpace_fin] at hscard
      exact hscard
    calc
      _ ≤ (5 : ℝ) ^ m * (1 / 256 : ℝ) ^ n := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (5 : ℝ) ^ n * (1 / 256 : ℝ) ^ n := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h₂ : μ A₂ ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ n) := by
    have hS : {z : Hilb ℝ n | meanL1 (WithLp.ofLp z) ≤ t} =
        {z | ∑ i, |z i| ≤ (n : ℝ) * t} := by
      ext z
      simp only [mem_ofPred_eq, meanL1, div_le_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n),
        mul_comm t (n : ℝ)]
    have hS' : MeasurableSet {z : Hilb ℝ n | meanL1 (WithLp.ofLp z) ≤ t} := by
      rw [hS]
      exact measurableSet_le (by fun_prop) measurable_const
    have hprob : stdGaussian (Hilb ℝ n) {z | meanL1 (WithLp.ofLp z) ≤ t} ≤
        ENNReal.ofReal ((6 * t) ^ n) := by
      rw [hS]
      exact stdGaussian_sum_abs_small_ball n ht
    have h := gaussian_bad_net r (fun z => meanL1 (WithLp.ofLp z) ≤ t)
      hS' hrunit (by positivity) hprob
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcard : (r.card : ℝ) ≤ ((2 : ℝ) ^ (36 : ℕ)) ^ m := by
      rw [finrank_euclideanSpace_fin] at hrcard
      have hconst : 1 + 2 / (t / 24) ≤ (2 : ℝ) ^ (36 : ℕ) := by norm_num [t]
      exact hrcard.trans (pow_le_pow_left₀ (by positivity) hconst _)
    have hcount : ((2 : ℝ) ^ (36 : ℕ)) ^ m ≤ ((2 : ℝ) ^ (24 : ℕ)) ^ n := by
      rw [← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hbase : 6 * t ≤ ((2 : ℝ) ^ (27 : ℕ))⁻¹ := by norm_num [t]
    calc
      _ ≤ ((2 : ℝ) ^ (24 : ℕ)) ^ n * (((2 : ℝ) ^ (27 : ℕ))⁻¹) ^ n :=
        mul_le_mul (hcard.trans hcount) (pow_le_pow_left₀ (by positivity) hbase _)
          (by positivity) (by positivity)
      _ = _ := by rw [← mul_pow]; norm_num
  have hgood (A : EuclideanSpace ℝ (Fin n × Fin m)) (hA₁ : A ∉ A₁) (hA₂ : A ∉ A₂) :
      Function.Injective (gaussianMatrixApply A) ∧ ‖gaussianMatrixApply A‖ ≤ 12 * Real.sqrt n ∧
        ∀ x, t / 24 * Real.sqrt (meanPair (WithLp.ofLp (gaussianMatrixApply A x))
          (WithLp.ofLp (gaussianMatrixApply A x))) ≤ meanL1 (WithLp.ofLp (gaussianMatrixApply A x)) := by
    have hU (x : Hilb ℝ m) (hx : ‖x‖ = 1) : x ∈ U := by simpa [U, mem_sphere] using hx
    have hup : ‖gaussianMatrixApply A‖ ≤ 12 * Real.sqrt n := by
      convert opNorm_le_two_of_net (gaussianMatrixApply A) s (fun x hx => hscover x (hU x hx))
        (show 0 ≤ 6 * Real.sqrt (n : ℝ) by positivity)
        (fun x hx => le_of_not_gt (fun h => hA₁ ⟨x,hx,h⟩)) using 1
      ring
    have hk := kashin_of_meanL1_net hn (gaussianMatrixApply A) r ht
      (show (0 : ℝ) < 12 by norm_num) hup
      (fun x hx => by simpa only [show (2 : ℝ) * 12 = 24 by norm_num] using hrcover x (hU x hx))
      (fun x hx => le_of_lt (lt_of_not_ge (fun h => hA₂ ⟨x,hx,h⟩)))
    refine ⟨?_, hup, by simpa only [show (2 : ℝ) * 12 = 24 by norm_num] using hk.2⟩
    intro x y hxy
    have hsub : gaussianMatrixApply A (x-y) = 0 := by rw [map_sub, hxy, sub_self]
    have hker := hk.1 (x-y)
    simp only [hsub, WithLp.ofLp_zero, meanL1, Pi.zero_apply, abs_zero, Finset.sum_const_zero,
      zero_div] at hker
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right hker (by positivity)) (norm_nonneg _)))
  have hsub : {A | ¬ (Function.Injective (gaussianMatrixApply A) ∧
        ‖gaussianMatrixApply A‖ ≤ 12 * Real.sqrt n ∧
        ∀ x, t / 24 * Real.sqrt (meanPair (WithLp.ofLp (gaussianMatrixApply A x))
          (WithLp.ofLp (gaussianMatrixApply A x))) ≤ meanL1 (WithLp.ofLp (gaussianMatrixApply A x)))} ⊆
        A₁ ∪ A₂ := by
    intro A hA
    by_contra hab
    exact hA (hgood A (fun hp => hab (Or.inl hp)) (fun hp => hab (Or.inr hp)))
  refine (measure_mono hsub).trans ((measure_union_le A₁ A₂).trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add h₁ h₂

theorem gaussianMatrix_kashin_bad_probability {n m : ℕ} (hn : 0 < n) (hmn : 3 * m ≤ 2 * n) :
    stdGaussian (EuclideanSpace ℝ (Fin n × Fin m))
      {A | ¬ (‖gaussianMatrixApply A‖ ≤ 12 * Real.sqrt n ∧
        ∀ x, (1 / 2 ^ (30 : ℕ) : ℝ) / 24 *
          Real.sqrt (meanPair (WithLp.ofLp (gaussianMatrixApply A x))
            (WithLp.ofLp (gaussianMatrixApply A x))) ≤
            meanL1 (WithLp.ofLp (gaussianMatrixApply A x)))} ≤
      ENNReal.ofReal ((1 / 16 : ℝ) ^ n + (1 / 8 : ℝ) ^ n) := by
  refine (measure_mono ?_).trans (gaussianMatrix_kashin_rank_bad_probability hn hmn)
  exact fun _ hA h => hA h.2

theorem gaussianMatrix_not_injective_probability {n m : ℕ} (hn : 0 < n) (hmn : 3 * m ≤ 2 * n) :
    stdGaussian (EuclideanSpace ℝ (Fin n × Fin m))
      {A | ¬ Function.Injective (gaussianMatrixApply A)} ≤
      ENNReal.ofReal ((1 / 16 : ℝ) ^ n + (1 / 8 : ℝ) ^ n) := by
  refine (measure_mono ?_).trans (gaussianMatrix_kashin_rank_bad_probability hn hmn)
  exact fun _ hA h => hA h.1

theorem gaussianMatrix_injective_probability_pos {n m : ℕ}
    (hn : 0 < n) (hmn : 3 * m ≤ 2 * n) :
    0 < stdGaussian (EuclideanSpace ℝ (Fin n × Fin m))
      {A | Function.Injective (gaussianMatrixApply A)} := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n × Fin m))
  let A := {A : EuclideanSpace ℝ (Fin n × Fin m) | Function.Injective (gaussianMatrixApply A)}
  have hcompl : μ Aᶜ < 1 := by
    refine (gaussianMatrix_not_injective_probability hn hmn).trans_lt ?_
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2
    have h₁ : (1 / 16 : ℝ) ^ n ≤ 1 / 16 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [pow_succ]
      exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    have h₂ : (1 / 8 : ℝ) ^ n ≤ 1 / 8 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [pow_succ]
      exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    linarith
  change 0 < μ A
  by_contra! h
  have hzero := le_antisymm h bot_le
  have hu := measure_union_le (μ := μ) A Aᶜ
  rw [union_compl_self, measure_univ, hzero, zero_add] at hu
  exact (not_lt_of_ge hu) hcompl

end ScalarPlusNuclear.Proofs
