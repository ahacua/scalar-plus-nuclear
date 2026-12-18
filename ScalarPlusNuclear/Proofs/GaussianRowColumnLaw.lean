import ScalarPlusNuclear.Proofs.GaussianHaarMarginal
import Mathlib.Probability.Independence.Basic

noncomputable section

open Set MeasureTheory ProbabilityTheory

namespace ScalarPlusNuclear.Proofs

/-- Assemble a rectangular Gaussian array from its Euclidean rows. -/
def gaussianMatrixOfRows {n d : ℕ} (r : Fin n → Hilb ℝ d) : EuclideanMatrix n d :=
  WithLp.toLp 2 (fun p => r p.1 p.2)

theorem continuous_gaussianMatrixOfRows {n d : ℕ} :
    Continuous (gaussianMatrixOfRows (n := n) (d := d)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n × Fin d => ℝ)).comp (continuous_pi fun p => ?_)
  exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) p.2).comp (continuous_apply p.1)

private theorem nestedScalarGaussian_map_uncurry {n d : ℕ} :
    (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin d => gaussianReal 0 1))).map
      (fun x : Fin n → Fin d → ℝ => Function.uncurry x) =
      Measure.pi (fun _ : Fin n × Fin d => gaussianReal 0 1) := by
  let F (x : Fin n → Fin d → ℝ) (p : Fin n × Fin d) := x p.1 p.2
  have hF : Measurable F := measurable_pi_iff.mpr fun p =>
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  symm
  apply Measure.pi_eq
  intro s hs
  change ((Measure.pi (fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1)).map F)
    (pi univ s) = _
  rw [Measure.map_apply hF (MeasurableSet.pi countable_univ fun p _ => hs p)]
  have heq : F ⁻¹' pi univ s = pi univ (fun i => pi univ (fun j => s (i,j))) := by
    ext x
    simp [F, Prod.forall]
  rw [heq, Measure.pi_pi, Fintype.prod_prod_type]
  simp only [Measure.pi_pi]

theorem measurePreserving_gaussianMatrixOfRows (n d : ℕ) :
    MeasurePreserving (gaussianMatrixOfRows (n := n) (d := d))
      (Measure.pi fun _ : Fin n => stdGaussian (Hilb ℝ d))
      (stdGaussian (EuclideanMatrix n d)) := by
  refine ⟨continuous_gaussianMatrixOfRows.measurable, ?_⟩
  let T (x : Fin n → Fin d → ℝ) (i : Fin n) : Hilb ℝ d := WithLp.toLp 2 (x i)
  have hT : Measurable T := measurable_pi_iff.mpr fun i =>
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.comp (measurable_pi_apply i)
  have hU : Measurable (fun x : Fin n → Fin d → ℝ => Function.uncurry x) :=
    measurable_pi_iff.mpr fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  rw [← map_pi_eq_stdGaussian (ι := Fin d), ← Measure.pi_map_pi
    (fun _ => (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.aemeasurable)]
  change ((Measure.pi (fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1)).map T).map
    gaussianMatrixOfRows = _
  rw [Measure.map_map continuous_gaussianMatrixOfRows.measurable hT]
  change (Measure.pi (fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1)).map
    (WithLp.toLp 2 ∘ fun x : Fin n → Fin d → ℝ => Function.uncurry x) = _
  rw [← Measure.map_map (PiLp.continuous_toLp 2 (fun _ : Fin n × Fin d => ℝ)).measurable hU,
    nestedScalarGaussian_map_uncurry, map_pi_eq_stdGaussian]

theorem hasLaw_gaussian_columns_of_iid_rows {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → Hilb ℝ d}
    (hX : ∀ i, HasLaw (X i) (stdGaussian (Hilb ℝ d)) P) (hInd : iIndepFun X P) :
    HasLaw (fun ω => euclideanColumn (gaussianMatrixOfRows (fun i : Fin n => X i.val ω)))
      (gaussianColumnLaw n d) P := by
  let R (ω : Ω) (i : Fin n) := X i.val ω
  have hR : HasLaw R (Measure.pi fun _ : Fin n => stdGaussian (Hilb ℝ d)) P :=
    (hInd.precomp Fin.val_injective).hasLaw_pi (fun i => hX i.val)
  have hA := (measurePreserving_gaussianMatrixOfRows n d).hasLaw.comp hR
  exact (hasLaw_map continuous_euclideanColumns.measurable.aemeasurable).fun_comp hA

end ScalarPlusNuclear.Proofs
