import ScalarPlusNuclear.Proofs.CotypeAveraging
import ScalarPlusNuclear.Proofs.GaussianRademacher
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped unitInterval BigOperators ENNReal

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The average Rademacher mean of the vectors retained independently with probability (p). -/
def bernoulliRademacherMean {d : ℕ} (x : Fin d → X) (p : I) : ℝ :=
  ∫ b : Fin d → Bool, rademacherMean (fun i => if b i then x i else 0)
    ∂Measure.pi (fun _ => bernoulliMeasure true false p)

private theorem integrable_finite_real {α : Type} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) (μ : Measure α) [IsFiniteMeasure μ] :
    Integrable f μ :=
  Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable (∑ a, ‖f a‖)
    (ae_of_all _ fun a => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ a))

private theorem bool_probability_eq {μ : Measure Bool} [IsProbabilityMeasure μ] {p : I}
    (hp : μ {true} = ENNReal.ofReal (p : ℝ)) : μ = bernoulliMeasure true false p := by
  have hbern : bernoulliMeasure true false p {true} = ENNReal.ofReal (p : ℝ) := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by simp)]
    change (unitInterval.toNNReal p : ℝ≥0∞) = ENNReal.ofReal (unitInterval.toNNReal p : ℝ)
    exact ENNReal.ofReal_coe_nnreal.symm
  apply Measure.ext_of_singleton
  intro b
  cases b
  · have hfalse : ({false} : Set Bool) = {true}ᶜ := by ext a; cases a <;> simp
    rw [hfalse, measure_compl (measurableSet_singleton _) (measure_ne_top _ _),
      measure_compl (measurableSet_singleton _) (measure_ne_top _ _), measure_univ, measure_univ,
      hp, hbern]
  · exact hp.trans hbern.symm

private theorem threshold_measurable (p : I) : Measurable (fun u : I => decide (u ≤ p)) := by
  have h : Measurable (fun u : I => if u ≤ p then true else false) :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  convert h using 1
  funext u
  by_cases hu : u ≤ p <;> simp [hu]

private theorem threshold_map (p : I) :
    (volume : Measure I).map (fun u : I => decide (u ≤ p)) = bernoulliMeasure true false p := by
  have : IsProbabilityMeasure ((volume : Measure I).map (fun u : I => decide (u ≤ p))) :=
    inferInstance
  apply bool_probability_eq
  rw [Measure.map_apply (threshold_measurable p) (measurableSet_singleton _)]
  simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.Iic] using
    unitInterval.volume_Iic p

/-- Independent retention is monotone in the probability of retaining a coordinate. -/
theorem bernoulliRademacherMean_mono {d : ℕ} (x : Fin d → X) {p q : I} (hpq : p ≤ q) :
    bernoulliRademacherMean x p ≤ bernoulliRademacherMean x q := by
  let μ : Measure (Fin d → I) := Measure.pi (fun _ => volume)
  let T (p : I) (u : Fin d → I) (i : Fin d) := decide (u i ≤ p)
  let f (b : Fin d → Bool) := rademacherMean (fun i => if b i then x i else 0)
  have hT (p : I) : Measurable (T p) :=
    Measurable.of_eval fun i => (threshold_measurable p).comp (measurable_pi_apply i)
  have hmap (p : I) : μ.map (T p) = Measure.pi (fun _ => bernoulliMeasure true false p) := by
    rw [Measure.pi_map_pi (fun _ => (threshold_measurable p).aemeasurable)]
    simp only [threshold_map]
  have hrepr (p : I) : bernoulliRademacherMean x p = ∫ u, f (T p u) ∂μ := by
    rw [← integral_map (hT p).aemeasurable (measurable_of_countable f).aestronglyMeasurable, hmap]
    rfl
  have hInt (p : I) : Integrable (fun u => f (T p u)) μ := by
    apply (integrable_map_measure (measurable_of_countable f).aestronglyMeasurable (hT p).aemeasurable).mp
    rw [hmap]
    exact integrable_finite_real f _
  rw [hrepr, hrepr]
  refine integral_mono (hInt p) (hInt q) fun u => ?_
  let y (i : Fin d) := if T q u i then x i else 0
  let t (i : Fin d) : ℝ := if T p u i then 1 else 0
  have ht (i) : |t i| ≤ 1 := by dsimp [t]; split <;> norm_num
  have he : (fun i => t i • y i) = fun i => if T p u i then x i else 0 := by
    funext i
    by_cases hi : u i ≤ p
    · simp [y, t, T, hi, hi.trans hpq]
    · simp [y, t, T, hi]
  simpa only [f, he, y] using rademacherMean_contraction y t ht

private theorem integral_uniformOn_univ_eq_expect {α : Type} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) :
    (∫ a, f a ∂uniformOn Set.univ) = 𝔼 a, f a := by
  have hm : (uniformOn Set.univ : Measure α) = (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count := by
    ext s _
    rw [uniformOn_univ, Measure.smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]
  rw [hm, integral_smul_measure, integral_count, Fintype.expect_eq_sum_div_card]
  simp [div_eq_mul_inv, mul_comm]

/-- A fixed color of a uniform independent (k)-coloring is a Bernoulli subset
with probability (1/k). -/
theorem bernoulliRademacherMean_eq_uniform_color {d k : ℕ} (x : Fin d → X) (j : Fin k)
    (p : I) (hp : (p : ℝ) = (k : ℝ)⁻¹) :
    bernoulliRademacherMean x p =
      (𝔼 c : Fin d → Fin k, 𝔼 e : Fin d → Bool, ‖colorSums x c e j‖) := by
  let ν : Measure (Fin k) := uniformOn Set.univ
  let T (c : Fin d → Fin k) (i : Fin d) := decide (c i = j)
  let f (b : Fin d → Bool) := rademacherMean (fun i => if b i then x i else 0)
  have : Nonempty (Fin k) := ⟨j⟩
  have hv (c : Fin k) : Measurable (fun u : Fin k => decide (u = c)) := measurable_of_countable _
  have hmap₀ : ν.map (fun u : Fin k => decide (u = j)) = bernoulliMeasure true false p := by
    have : IsProbabilityMeasure (ν.map (fun u : Fin k => decide (u = j))) :=
      inferInstance
    apply bool_probability_eq
    rw [Measure.map_apply (hv j) (measurableSet_singleton _)]
    change uniformOn Set.univ {u : Fin k | decide (u = j) = true} = _
    have hk : 0 < (k : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
    simp [uniformOn_univ, hp, ENNReal.ofReal_inv_of_pos hk]
  have hmap : (uniformOn Set.univ : Measure (Fin d → Fin k)).map T =
      Measure.pi (fun _ => bernoulliMeasure true false p) := by
    rw [show (Set.univ : Set (Fin d → Fin k)) = Set.univ.pi (fun _ => Set.univ) by simp,
      uniformOn_pi, Measure.pi_map_pi (fun _ => (hv j).aemeasurable)]
    change (Measure.pi fun _ : Fin d => ν.map (fun u => decide (u = j))) = _
    simp_rw [hmap₀]
  have hT : Measurable T := measurable_of_countable _
  change (∫ b, f b ∂Measure.pi _) = _
  rw [← hmap, integral_map hT.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    integral_uniformOn_univ_eq_expect]
  refine Finset.expect_congr rfl (fun c _ => ?_)
  unfold f
  rw [rademacherMean_eq_sign_average, Fintype.expect_eq_sum_div_card]
  simp only [T, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  refine Finset.sum_congr rfl (fun e _ => congrArg norm ?_)
  unfold colorSums
  exact Finset.sum_congr rfl (fun i _ => by
    change (if e i then (1 : ℝ) else -1) • (if decide (c i = j) then x i else 0) =
      (if c i = j then (if e i then (1 : ℝ) else -1) • x i else 0)
    by_cases h : c i = j <;> simp [h])

/-- Any independent retention probability at most (1/k) satisfies the bound
for a single uniform color class among (k) classes. -/
theorem bernoulliRademacherMean_le_of_small_probability {C : ℝ}
    (hC : ∀ (m : ℕ) (y : Fin m → X),
      Real.sqrt (Real.sqrt (∑ j, ‖y j‖ ^ 4)) ≤ C * rademacherMean y)
    {d k : ℕ} (x : Fin d → X) (j : Fin k) (p : I) (hp : (p : ℝ) ≤ (k : ℝ)⁻¹) :
    Real.sqrt (Real.sqrt k) * bernoulliRademacherMean x p ≤ C * rademacherMean x := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  let q : I := ⟨(k : ℝ)⁻¹, inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ hk⟩
  have hpq : p ≤ q := hp
  apply le_trans (mul_le_mul_of_nonneg_left (bernoulliRademacherMean_mono x hpq) (by positivity))
  rw [bernoulliRademacherMean_eq_uniform_color x j q rfl]
  exact rademacherMean_fixed_color_le hC x j

/-- A one-dimensional standard Gaussian tail probability for the absolute value. -/
def gaussianTail (t : ℝ) : I :=
  ⟨(gaussianReal 0 1).real {a | t < |a|}, measureReal_nonneg, measureReal_le_one⟩

private theorem gaussianThreshold_measurable (t : ℝ) : Measurable (fun a : ℝ => decide (t < |a|)) := by
  have h : Measurable (fun a : ℝ => if t < |a| then true else false) :=
    Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
      measurable_const measurable_const
  convert h using 1
  funext a
  by_cases ha : t < |a| <;> simp [ha]

private theorem gaussianThreshold_map (t : ℝ) :
    (gaussianReal 0 1).map (fun a : ℝ => decide (t < |a|)) =
      bernoulliMeasure true false (gaussianTail t) := by
  apply bool_probability_eq
  rw [Measure.map_apply (gaussianThreshold_measurable t) (measurableSet_singleton _)]
  change (gaussianReal 0 1) ((fun a : ℝ => decide (t < |a|)) ⁻¹' {true}) =
    ENNReal.ofReal ((gaussianReal 0 1).real {a | t < |a|})
  simp only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Selecting the coordinates of a standard Gaussian whose magnitudes exceed
a threshold yields exactly the corresponding independent Bernoulli selectors. -/
theorem integral_gaussian_tail_rademacherMean {d : ℕ} (x : Fin d → X) (t : ℝ) :
    (∫ g : Hilb ℝ d, rademacherMean (fun i => if t < |g i| then x i else 0)
      ∂stdGaussian (Hilb ℝ d)) = bernoulliRademacherMean x (gaussianTail t) := by
  let T (g : Hilb ℝ d) (i : Fin d) := decide (t < |g i|)
  let f (b : Fin d → Bool) := rademacherMean (fun i => if b i then x i else 0)
  have hT : Measurable T := Measurable.of_eval fun i =>
    (gaussianThreshold_measurable t).comp (by fun_prop)
  have hmap : (stdGaussian (Hilb ℝ d)).map T =
      Measure.pi (fun _ => bernoulliMeasure true false (gaussianTail t)) := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map hT (by fun_prop)]
    change (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map
      (fun (u : Fin d → ℝ) i => decide (t < |u i|)) = _
    rw [Measure.pi_map_pi (fun _ => (gaussianThreshold_measurable t).aemeasurable)]
    simp_rw [gaussianThreshold_map]
  have hf (g : Hilb ℝ d) : f (T g) = rademacherMean (fun i => if t < |g i| then x i else 0) := by
    simp only [f, T, decide_eq_true_eq]
  simp_rw [← hf]
  rw [← integral_map hT.aemeasurable (measurable_of_countable f).aestronglyMeasurable, hmap]
  rfl

/-- The eighth-moment Markov bound on the one-dimensional Gaussian tail. -/
theorem gaussianTail_le_div_eighth {t : ℝ} (ht : 0 < t) :
    (gaussianTail t : ℝ) ≤ (∫ a : ℝ, |a| ^ 8 ∂gaussianReal 0 1) / t ^ 8 := by
  let μ := gaussianReal 0 1
  let A := {a : ℝ | t < |a|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const continuous_abs.measurable
  have hi₀ : Integrable (fun a : ℝ => |a| ^ 8) μ :=
    integrable_pow_abs_of_mem_interior_integrableExpSet (X := id) (by simp [μ]) 8
  have hconst : Integrable (A.indicator (fun _ : ℝ => t ^ 8)) μ :=
    (integrable_const _).indicator hA
  have hle (a : ℝ) : A.indicator (fun _ : ℝ => t ^ 8) a ≤ |a| ^ 8 := by
    by_cases ha : a ∈ A
    · rw [Set.indicator_of_mem ha]
      exact pow_le_pow_left₀ ht.le ha.le 8
    · rw [Set.indicator_of_notMem ha]
      positivity
  have H := integral_mono hconst hi₀ hle
  rw [integral_indicator hA, integral_const] at H
  apply (le_div_iff₀ (pow_pos ht 8)).2
  simpa only [gaussianTail, Measure.real, Measure.restrict_apply_univ, smul_eq_mul] using H

end ScalarPlusNuclear.Proofs
