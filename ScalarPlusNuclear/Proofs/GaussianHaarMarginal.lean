import ScalarPlusNuclear.Proofs.OrthogonalFrameMarginal
import ScalarPlusNuclear.Proofs.GaussianColumnInvariance
import ScalarPlusNuclear.Proofs.GaussianKashinProbability
import Mathlib.Probability.ConditionalProbability

noncomputable section

open Set MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ProbabilityTheory ENNReal

namespace ScalarPlusNuclear.Proofs

theorem continuous_euclideanColumns {n d : ℕ} :
    Continuous (fun A : EuclideanMatrix n d => euclideanColumn A) := by
  refine continuous_pi fun j => (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp ?_
  exact continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Fin n × Fin d => ℝ) (i,j)

theorem linearIndependent_euclideanColumn_iff {n d : ℕ} (A : EuclideanMatrix n d) :
    LinearIndependent ℝ (euclideanColumn A) ↔ Function.Injective (gaussianMatrixApply A) := by
  rw [Fintype.linearIndependent_iffₛ]
  constructor
  · intro h x y hxy
    rw [gaussianMatrixApply_eq_sum_columns, gaussianMatrixApply_eq_sum_columns] at hxy
    exact PiLp.ext (h _ _ hxy)
  · intro h x y hxy i
    have heq := h (a₁ := WithLp.toLp 2 x) (a₂ := WithLp.toLp 2 y) (by
      rw [gaussianMatrixApply_eq_sum_columns, gaussianMatrixApply_eq_sum_columns]
      exact hxy)
    exact congrArg (fun a : Hilb ℝ d => a i) heq

/-- Law of the columns of the rectangular standard Gaussian matrix. -/
def gaussianColumnLaw (n d : ℕ) : Measure (Fin d → Hilb ℝ n) :=
  (stdGaussian (EuclideanMatrix n d)).map euclideanColumn

instance gaussianColumnLaw_probability (n d : ℕ) :
    IsProbabilityMeasure (gaussianColumnLaw n d) :=
  ⟨by rw [gaussianColumnLaw, Measure.map_apply continuous_euclideanColumns.measurable
    MeasurableSet.univ, preimage_univ, measure_univ]⟩

theorem gaussianColumnLaw_map_orthogonalFramesAct {n d : ℕ} (u : OrthogonalFrame n) :
    (gaussianColumnLaw n d).map (orthogonalFramesAct u) = gaussianColumnLaw n d := by
  have hu : Measurable (orthogonalFramesAct (d := d) u) :=
    (continuous_orthogonalFramesAct (d := d)).measurable.of_uncurry_left
  have h := continuous_euclideanColumns (n := n) (d := d)
  let Q := orthogonalFrameAction u
  rw [gaussianColumnLaw, Measure.map_map hu h.measurable]
  change (stdGaussian (EuclideanMatrix n d)).map
      (euclideanColumn ∘ matrixRotateColumns Q) = _
  rw [← Measure.map_map h.measurable (matrixRotateColumns Q).continuous.measurable,
    stdGaussian_map_matrixRotateColumns]

theorem gaussianColumnLaw_independent_pos {n d : ℕ} (hn : 0 < n) (hd : 3 * d ≤ 2 * n) :
    0 < gaussianColumnLaw n d {f | LinearIndependent ℝ f} := by
  rw [gaussianColumnLaw, Measure.map_apply continuous_euclideanColumns.measurable
    measurableSet_independent_hilbert_family]
  exact (gaussianMatrix_injective_probability_pos hn hd).trans_le (measure_mono
    fun A hA => (linearIndependent_euclideanColumn_iff A).mpr hA)

theorem gaussianColumnLaw_not_independent_le {n d : ℕ} (hn : 0 < n) (hd : 3 * d ≤ 2 * n) :
    gaussianColumnLaw n d {f | ¬ LinearIndependent ℝ f} ≤
      ENNReal.ofReal ((1 / 16 : ℝ) ^ n + (1 / 8 : ℝ) ^ n) := by
  change gaussianColumnLaw n d {f | LinearIndependent ℝ f}ᶜ ≤ _
  rw [gaussianColumnLaw, Measure.map_apply continuous_euclideanColumns.measurable
    measurableSet_independent_hilbert_family.compl]
  refine (measure_mono ?_).trans (gaussianMatrix_not_injective_probability hn hd)
  intro A hA h
  exact hA ((linearIndependent_euclideanColumn_iff A).mpr h)

/-- Conditioning on independent columns can increase a measurable bad-event
probability by at most two in the dimensions used for the Haar transfer. -/
theorem gaussianColumnLaw_cond_independent_le {n d : ℕ} (hn : 0 < n) (hd : 3 * d ≤ 2 * n)
    (S : Set (Fin d → Hilb ℝ n)) :
    (gaussianColumnLaw n d)[S | {f | LinearIndependent ℝ f}] ≤ 2 * gaussianColumnLaw n d S := by
  let μ := gaussianColumnLaw n d
  let E : Set (Fin d → Hilb ℝ n) := {f | LinearIndependent ℝ f}
  have hE : MeasurableSet E := measurableSet_independent_hilbert_family
  have hbad : μ Eᶜ ≤ 1 / 2 := by
    refine (gaussianColumnLaw_not_independent_le hn hd).trans ?_
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hpow {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : r ^ (j + 1) ≤ r := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hr (pow_le_one₀ hr hr')
    have h : (1 / 16 : ℝ) ^ (j + 1) + (1 / 8 : ℝ) ^ (j + 1) ≤ 1 / 2 := by
      linarith [hpow (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num),
        hpow (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)]
    simpa using ENNReal.ofReal_le_ofReal h
  have hsum := measure_add_measure_compl (μ := μ) hE
  rw [measure_univ] at hsum
  have hmass : (1 / 2 : ℝ≥0∞) ≤ μ E := by
    have hsum' := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (measure_ne_top μ E) (measure_ne_top μ Eᶜ), ENNReal.toReal_one] at hsum'
    have hbad' := ENNReal.toReal_mono (show (1 / 2 : ℝ≥0∞) ≠ ∞ by norm_num) hbad
    apply (ENNReal.toReal_le_toReal (by norm_num) (measure_ne_top μ E)).mp
    norm_num at hbad' ⊢
    linarith
  rw [cond_apply hE]
  refine mul_le_mul' ?_ (measure_mono inter_subset_right)
  simpa using ENNReal.inv_le_inv.mpr hmass

private theorem independent_preimage_orthogonalFramesAct {n d : ℕ} (u : OrthogonalFrame n) :
    orthogonalFramesAct u ⁻¹' {f : Fin d → Hilb ℝ n | LinearIndependent ℝ f} =
      {f : Fin d → Hilb ℝ n | LinearIndependent ℝ f} := by
  ext f
  change LinearIndependent ℝ (orthogonalFrameAction u ∘ f) ↔ LinearIndependent ℝ f
  simp only [Fintype.linearIndependent_iffₛ, Function.comp_apply, ← map_smul, ← map_sum,
    (orthogonalFrameAction u).injective.eq_iff]

/-- The Gaussian matrix, conditioned to have independent columns, gives the
same orthonormalized column law as the corresponding columns of a Haar frame. -/
theorem gramSchmidtNormed_gaussianColumnLaw_eq_orthogonalHaar {n d : ℕ}
    (e : Fin d ↪ Fin n) (hn : 0 < n) (hd : 3 * d ≤ 2 * n) :
    ((gaussianColumnLaw n d)[|{f | LinearIndependent ℝ f}]).map (gramSchmidtNormed ℝ) =
      (orthogonalHaar n).map (fun u => orthogonalFramesAct u (fun i => unitVec ℝ (e i))) := by
  let μ := gaussianColumnLaw n d
  let E : Set (Fin d → Hilb ℝ n) := {f | LinearIndependent ℝ f}
  have hE : MeasurableSet E := measurableSet_independent_hilbert_family
  have : IsProbabilityMeasure μ[|E] :=
    cond_isProbabilityMeasure (gaussianColumnLaw_independent_pos hn hd).ne'
  apply gramSchmidtNormed_map_eq_orthogonalHaar e μ[|E] _ (ae_cond_mem hE)
  intro u
  have hu : Measurable (orthogonalFramesAct (d := d) u) :=
    (continuous_orthogonalFramesAct (d := d)).measurable.of_uncurry_left
  ext S hS
  rw [Measure.map_apply hu hS, cond_apply hE, cond_apply hE]
  congr 1
  calc
    μ (E ∩ orthogonalFramesAct u ⁻¹' S) =
        μ (orthogonalFramesAct u ⁻¹' (E ∩ S)) := by
      rw [preimage_inter, independent_preimage_orthogonalFramesAct]
    _ = μ (E ∩ S) := by
      rw [← Measure.map_apply hu (hE.inter hS)]
      exact congrArg (fun t : Measure (Fin d → Hilb ℝ n) => t (E ∩ S))
        (gaussianColumnLaw_map_orthogonalFramesAct u)

end ScalarPlusNuclear.Proofs
