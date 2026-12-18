import ScalarPlusNuclear.Proofs.GaussianHaarMarginal
import ScalarPlusNuclear.Proofs.MatrixMasks
import ScalarPlusNuclear.Proofs.OrthonormalACBlock
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal ProbabilityTheory Topology

namespace ScalarPlusNuclear.Proofs

def gaussianKashinConstant : ℝ := (1 / 2 ^ (30 : ℕ) : ℝ) / 24

theorem gaussianKashinConstant_pos : 0 < gaussianKashinConstant := by
  norm_num [gaussianKashinConstant]

theorem gaussianKashinConstant_le_one : gaussianKashinConstant ≤ 1 := by
  norm_num [gaussianKashinConstant]

theorem isClosed_kashinColumnSpan (n m : ℕ) (κ : ℝ) :
    IsClosed {f : Fin m → Hilb ℝ n | EuclideanKashin κ (Submodule.span ℝ (range f))} := by
  let L (c : Fin m → ℝ) (f : Fin m → Hilb ℝ n) := ∑ j, c j • f j
  have hL (c : Fin m → ℝ) : Continuous (L c) := continuous_finsetSum Finset.univ
    fun j _ => (continuous_const : Continuous (fun _ : Fin m → Hilb ℝ n => c j)).smul
      (continuous_apply j : Continuous (fun f : Fin m → Hilb ℝ n => f j))
  let A (c : Fin m → ℝ) (f : Fin m → Hilb ℝ n) :=
    κ * (‖L c f‖ / Real.sqrt (n : ℝ))
  let B (c : Fin m → ℝ) (f : Fin m → Hilb ℝ n) := (∑ i, |(L c f) i|) / (n : ℝ)
  have he : {f : Fin m → Hilb ℝ n | EuclideanKashin κ (Submodule.span ℝ (range f))} =
      ⋂ c : Fin m → ℝ, {f | A c f ≤ B c f} := by
    ext f
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro hf c
      have h := hf (L c f) ((Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c, rfl⟩)
      change κ * Real.sqrt (meanPair (hilbertCoordinates n (L c f)) (hilbertCoordinates n (L c f))) ≤
        meanL1 (hilbertCoordinates n (L c f)) at h
      simpa only [A, B, ← meanL1_hilbertCoordinates, ← sqrt_meanPair_hilbertCoordinates] using h
    · intro hf x hx
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
      change L c f = x at hc
      rw [← hc]
      change κ * Real.sqrt (meanPair (hilbertCoordinates n (L c f)) (hilbertCoordinates n (L c f))) ≤
        meanL1 (hilbertCoordinates n (L c f))
      simpa only [A, B, ← meanL1_hilbertCoordinates, ← sqrt_meanPair_hilbertCoordinates] using hf c
  rw [he]
  refine isClosed_iInter fun c => isClosed_le
    (continuous_const.mul ((hL c).norm.div_const _)) ?_
  exact (continuous_finsetSum Finset.univ fun i _ =>
    ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp (hL c)).abs).div_const _

/-- The span of the indicated columns of a Haar rotation. -/
def haarSelectedSpan {n m : ℕ} (e : Fin m ↪ Fin n) (u : OrthogonalFrame n) :
    Submodule ℝ (Hilb ℝ n) :=
  Submodule.span ℝ (range (orthogonalFramesAct u (fun i => unitVec ℝ (e i))))

theorem orthogonalHaar_kashin_bad_probability {n m : ℕ} (e : Fin m ↪ Fin n)
    (hn : 0 < n) (hmn : 3 * m ≤ 2 * n) :
    orthogonalHaar n {u | ¬ EuclideanKashin gaussianKashinConstant (haarSelectedSpan e u)} ≤
      2 * ENNReal.ofReal ((1 / 16 : ℝ) ^ n + (1 / 8 : ℝ) ^ n) := by
  let H (u : OrthogonalFrame n) := orthogonalFramesAct u (fun i => unitVec ℝ (e i))
  let S := {f : Fin m → Hilb ℝ n | ¬ EuclideanKashin gaussianKashinConstant (Submodule.span ℝ (range f))}
  have hS : MeasurableSet S := (isClosed_kashinColumnSpan n m _).measurableSet.compl
  have hH : Measurable H :=
    (continuous_orthogonalFramesAct.comp (continuous_id.prodMk continuous_const)).measurable
  have hGS : gramSchmidtNormed ℝ ⁻¹' S = S := by
    ext f
    change (¬ EuclideanKashin _ (Submodule.span ℝ (range (gramSchmidtNormed ℝ f)))) ↔
      (¬ EuclideanKashin _ (Submodule.span ℝ (range f)))
    rw [span_gramSchmidtNormed_range, span_gramSchmidt]
  change orthogonalHaar n (H ⁻¹' S) ≤ _
  rw [← Measure.map_apply hH hS, ← gramSchmidtNormed_gaussianColumnLaw_eq_orthogonalHaar e hn hmn,
    Measure.map_apply measurable_gramSchmidtNormed hS, hGS]
  refine (gaussianColumnLaw_cond_independent_le hn hmn S).trans (mul_le_mul' le_rfl ?_)
  rw [gaussianColumnLaw, Measure.map_apply continuous_euclideanColumns.measurable hS]
  refine (measure_mono ?_).trans (gaussianMatrix_kashin_bad_probability hn hmn)
  intro A hA hgood
  apply hA
  intro x hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  have he : gaussianMatrixApply A (WithLp.toLp 2 c) = x := by
    rw [gaussianMatrixApply_eq_sum_columns]
    exact hc
  have h := hgood.2 (WithLp.toLp 2 c)
  rwa [he] at h

theorem tendsto_haarKashin_bound :
    Tendsto (fun n : ℕ => 2 * ENNReal.ofReal ((1 / 16 : ℝ) ^ n + (1 / 8 : ℝ) ^ n)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => (1 / 16 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h₂ : Tendsto (fun n : ℕ => (1 / 8 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpow : Tendsto (fun n : ℕ => (1 / 16 : ℝ) ^ n + (1 / 8 : ℝ) ^ n) atTop (𝓝 (0 : ℝ)) := by
    simpa only [add_zero] using h₁.add h₂
  have h := (ENNReal.continuous_ofReal.tendsto 0).comp hpow
  rw [ENNReal.ofReal_zero] at h
  simpa only [Function.comp_def, mul_zero] using ENNReal.Tendsto.const_mul (a := 2) h
    (Or.inr (by norm_num))

end ScalarPlusNuclear.Proofs
