import ScalarPlusNuclear.Proofs.BlockSampling
import ScalarPlusNuclear.Proofs.GaussianFrameNormalization

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace ScalarPlusNuclear.Proofs

/-- The closed set of row samples whose normalized Lipschitz tests are within
the specified tolerance of the Gaussian integrals. -/
def gaussianRowBound (d n : ℕ) (ε : ℝ) : Set (Fin n → Hilb ℝ d) :=
  {r | ∀ (φ : Hilb ℝ d → ℝ), LipschitzWith 1 φ → φ 0 = 0 →
    |(∑ t, φ (r t)) / (n : ℝ) - ∫ x, φ x ∂(stdGaussian (Hilb ℝ d))| ≤ ε}

theorem isClosed_gaussianRowBound (d n : ℕ) (ε : ℝ) : IsClosed (gaussianRowBound d n ε) := by
  let F (φ : Hilb ℝ d → ℝ) (r : Fin n → Hilb ℝ d) :=
    |(∑ t, φ (r t)) / (n : ℝ) - ∫ x, φ x ∂(stdGaussian (Hilb ℝ d))|
  have heq : gaussianRowBound d n ε =
      ⋂ (φ : Hilb ℝ d → ℝ) (_ : LipschitzWith 1 φ) (_ : φ 0 = 0), {r | F φ r ≤ ε} := by
    ext r
    simp [F, gaussianRowBound]
  rw [heq]
  refine isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_iInter fun _ =>
    isClosed_le ?_ continuous_const
  exact ((continuous_finsetSum Finset.univ fun t _ =>
    hφ.continuous.comp (continuous_apply t)).div_const _ |>.sub continuous_const).abs

theorem UniformGaussianRowError.mem_gaussianRowBound {d n : ℕ}
    {r : Fin n → Hilb ℝ d} {ε : ℝ} (h : UniformGaussianRowError r ε) :
    r ∈ gaussianRowBound d n ε :=
  fun φ hφ hzero => (h φ hφ hzero).le

theorem gaussianRowBound_map {d n : ℕ} {ε : ℝ} {r : Fin n → Hilb ℝ d}
    (U : Hilb ℝ d ≃ₗᵢ[ℝ] Hilb ℝ d) (h : r ∈ gaussianRowBound d n ε) :
    U ∘ r ∈ gaussianRowBound d n ε := by
  intro φ hφ hzero
  have hcomp : LipschitzWith 1 (φ ∘ U) := by
    simpa using hφ.comp U.isometry.lipschitzWith
  have hInt : (∫ x, φ (U x) ∂(stdGaussian (Hilb ℝ d))) =
      (∫ x, φ x ∂(stdGaussian (Hilb ℝ d))) := by
    rw [← integral_map U.continuous.measurable.aemeasurable
      hφ.continuous.aestronglyMeasurable, stdGaussian_map U]
  simpa only [Function.comp_apply, hInt] using h (φ ∘ U) hcomp (by simp [hzero])

theorem rowError_of_row_mem_gaussianRowBound {d j : ℕ} {b : ACBlock d}
    (h : b.row ∈ gaussianRowBound d b.N ((1 / 2) ^ j)) : RowError b j := by
  intro φ L hφ hhom
  have hφ₀ : φ 0 = 0 := by simpa using hhom 0 (by norm_num) 0
  by_cases hL : L = 0
  · subst L
    have hzero (x : Hilb ℝ d) : φ x = 0 := by
      have hdist := hφ.dist_le_mul x 0
      simp only [hφ₀, NNReal.coe_zero, zero_mul] at hdist
      exact eq_of_dist_eq_zero (le_antisymm hdist dist_nonneg)
    simp [ACBlock.rowAverage, hzero]
  · have hp : 0 < (L : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero hL)
    let ψ (x : Hilb ℝ d) := φ x / (L : ℝ)
    have hψ : LipschitzWith 1 ψ := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [NNReal.coe_one, one_mul, Real.dist_eq, show ψ x - ψ y =
        (φ x - φ y) / (L : ℝ) by dsimp [ψ]; ring, abs_div, abs_of_pos hp, div_le_iff₀ hp,
        mul_comm, ← Real.dist_eq]
      exact hφ.dist_le_mul x y
    have htest := h ψ hψ (by simp [ψ, hφ₀])
    dsimp only [ψ] at htest
    have havg : (∑ t, φ (b.row t) / (L : ℝ)) / (b.N : ℝ) =
        b.rowAverage φ / (L : ℝ) := by
      rw [← Finset.sum_div, ACBlock.rowAverage, div_div, div_div, mul_comm]
    rw [havg, integral_div, ← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp,
      mul_comm _ (L : ℝ)] at htest
    exact htest

theorem tendsto_measure_not_mem_gaussianRowBound {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {rows : ∀ n, Ω → Fin n → Hilb ℝ d} {ε : ℝ}
    (hmeas : ∀ n, Measurable (rows n))
    (hae : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, rows n ω ∈ gaussianRowBound d n ε) :
    Tendsto (fun n => P {ω | rows n ω ∉ gaussianRowBound d n ε}) atTop (𝓝 0) := by
  refine tendsto_measure_zero_of_ae_eventually_notMem _ (fun n => ?_) ?_
  · exact (isClosed_gaussianRowBound d n ε).measurableSet.compl.preimage (hmeas n)
  · filter_upwards [hae] with ω hω
    exact hω.mono (fun _ hn => not_not_intro hn)

end ScalarPlusNuclear.Proofs
