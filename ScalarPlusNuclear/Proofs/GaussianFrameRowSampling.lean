import ScalarPlusNuclear.Proofs.GaussianRowEvents
import ScalarPlusNuclear.Proofs.GaussianRowColumnLaw
import ScalarPlusNuclear.Proofs.OrthonormalACBlock
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal ProbabilityTheory Topology

namespace ScalarPlusNuclear.Proofs

theorem continuous_normalizedFrameRows {n d : ℕ} :
    Continuous (normalizedFrameRows : (Fin d → Hilb ℝ n) → Fin n → Hilb ℝ d) := by
  refine continuous_pi fun a => (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp ?_
  exact continuous_pi fun i => continuous_const.mul
    ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) a).comp (continuous_apply i))

private theorem gramSchmidtNormed_rows_mem_of_corrected {n d : ℕ} (hn : 0 < n)
    (r : Fin n → Hilb ℝ d) (C : Hilb ℝ d →ₗ[ℝ] Hilb ℝ d)
    (hcov : ∀ i j : Fin d, (∑ a, C (r a) i * C (r a) j) / (n : ℝ) = if i = j then 1 else 0)
    {ε : ℝ} (hgood : UniformGaussianRowError (C ∘ r) ε) :
    normalizedFrameRows (gramSchmidtNormed ℝ (frameColumns r)) ∈ gaussianRowBound d n ε := by
  obtain ⟨v, hv, hspan, hrows⟩ := exists_frameOf_correctedRows hn r C hcov
  have hI : LinearIndependent ℝ (frameColumns r) := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Set.finrank, ← hspan, finrank_span_eq_card hv.linearIndependent]
  let g := gramSchmidtNormed ℝ (frameColumns r)
  have hg : Orthonormal ℝ g := gramSchmidtNormed_orthonormal hI
  have hgspan : Submodule.span ℝ (Set.range g) = Submodule.span ℝ (Set.range (frameColumns r)) :=
    (span_gramSchmidtNormed_range (𝕜 := ℝ) _).trans (span_gramSchmidt ℝ _)
  obtain ⟨U, hU⟩ := normalizedFrameRows_changeOfBasis g v hg hv (hgspan.trans hspan.symm)
  have he : normalizedFrameRows g = U.symm ∘ C ∘ r := by
    funext a
    rw [hU a, hrows]
    rfl
  rw [show gramSchmidtNormed ℝ (frameColumns r) = g from rfl, he]
  exact (hgood.map U.symm).mem_gaussianRowBound

/-- Column tuples that fail the uniform Gaussian row estimate after orthonormalization. -/
def gaussianColumnBadRows (d n : ℕ) (ε : ℝ) : Set (Fin d → Hilb ℝ n) :=
  {f | normalizedFrameRows (gramSchmidtNormed ℝ f) ∉ gaussianRowBound d n ε}

theorem measurableSet_gaussianColumnBadRows (d n : ℕ) (ε : ℝ) :
    MeasurableSet (gaussianColumnBadRows d n ε) :=
  (isClosed_gaussianRowBound d n ε).measurableSet.compl.preimage
    (continuous_normalizedFrameRows.measurable.comp measurable_gramSchmidtNormed)

theorem tendsto_gaussianColumnLaw_bad_normalizedRows (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => gaussianColumnLaw n d (gaussianColumnBadRows d n ε)) atTop (𝓝 0) := by
  obtain ⟨Ω, _, P, X, hmeas, hX, hi, hP⟩ := exists_iid ℕ (stdGaussian (Hilb ℝ d))
  let _ : IsProbabilityMeasure P := hP
  let F (n : ℕ) (ω : Ω) : Fin d → Hilb ℝ n := frameColumns (fun i : Fin n => X i.val ω)
  let R (n : ℕ) (ω : Ω) : Fin n → Hilb ℝ d := normalizedFrameRows (gramSchmidtNormed ℝ (F n ω))
  have hF (n : ℕ) : Measurable (F n) := by
    change Measurable (fun ω => euclideanColumn (gaussianMatrixOfRows (fun i : Fin n => X i.val ω)))
    exact continuous_euclideanColumns.measurable.comp (continuous_gaussianMatrixOfRows.measurable.comp
      (measurable_pi_iff.mpr fun i : Fin n => hmeas i.val))
  have hR (n : ℕ) : Measurable (R n) := continuous_normalizedFrameRows.measurable.comp
    (measurable_gramSchmidtNormed.comp (hF n))
  have hae : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, R n ω ∈ gaussianRowBound d n ε := by
    filter_upwards [ae_eventually_normalized_gaussian_rows hX hi hε] with ω hω
    filter_upwards [hω, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
    obtain ⟨C, hcov, hgood⟩ := hn
    exact gramSchmidtNormed_rows_mem_of_corrected hnpos (fun i : Fin n => X i.val ω) C hcov hgood
  have heq (n : ℕ) :
      P {ω | R n ω ∉ gaussianRowBound d n ε} = gaussianColumnLaw n d (gaussianColumnBadRows d n ε) :=
    (hasLaw_gaussian_columns_of_iid_rows (n := n) hX hi).measure_eq
      (measurableSet_gaussianColumnBadRows d n ε)
  simpa only [← heq] using tendsto_measure_not_mem_gaussianRowBound hR hae

/-- Haar frame rotations that fail the row estimate for the given middle columns. -/
def haarBadRows {d n : ℕ} (e : Fin d ↪ Fin n) (ε : ℝ) : Set (OrthogonalFrame n) :=
  {u | normalizedFrameRows (orthogonalFramesAct u (fun i => unitVec ℝ (e i))) ∉ gaussianRowBound d n ε}

theorem orthogonalHaar_badRows_le {n d : ℕ} (e : Fin d ↪ Fin n) (hn : 0 < n)
    (hd : 3 * d ≤ 2 * n) (ε : ℝ) :
    orthogonalHaar n (haarBadRows e ε) ≤ 2 * gaussianColumnLaw n d (gaussianColumnBadRows d n ε) := by
  let G := gramSchmidtNormed ℝ (E := Hilb ℝ n) (ι := Fin d)
  let H (u : OrthogonalFrame n) := orthogonalFramesAct u (fun i => unitVec ℝ (e i))
  let S := {f : Fin d → Hilb ℝ n | normalizedFrameRows f ∉ gaussianRowBound d n ε}
  have hS : MeasurableSet S := (isClosed_gaussianRowBound d n ε).measurableSet.compl.preimage
    continuous_normalizedFrameRows.measurable
  have hH : Measurable H :=
    (continuous_orthogonalFramesAct.comp (continuous_id.prodMk continuous_const)).measurable
  change orthogonalHaar n (H ⁻¹' S) ≤ _
  rw [← Measure.map_apply hH hS, ← gramSchmidtNormed_gaussianColumnLaw_eq_orthogonalHaar e hn hd,
    Measure.map_apply (show Measurable G from measurable_gramSchmidtNormed) hS]
  exact gaussianColumnLaw_cond_independent_le hn hd (gaussianColumnBadRows d n ε)

theorem eventually_orthogonalHaar_badRows_lt (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ e : Fin d ↪ Fin n, orthogonalHaar n (haarBadRows e ε) < δ := by
  have hlim : Tendsto (fun n => 2 * gaussianColumnLaw n d (gaussianColumnBadRows d n ε))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := 2)
      (tendsto_gaussianColumnLaw_bad_normalizedRows d hε) (Or.inr (by norm_num))
  filter_upwards [(tendsto_order.mp hlim).2 δ hδ, eventually_gt_atTop (0 : ℕ),
    eventually_ge_atTop (3 * d)] with n h hn hd e
  exact (orthogonalHaar_badRows_le e hn (by omega) ε).trans_lt h

end ScalarPlusNuclear.Proofs
