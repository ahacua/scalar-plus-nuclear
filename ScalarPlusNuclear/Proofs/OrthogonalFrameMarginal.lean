import ScalarPlusNuclear.Proofs.OrthogonalHaar
import ScalarPlusNuclear.Proofs.HaarOrbitLaw
import ScalarPlusNuclear.Proofs.MeasurableGramSchmidt

noncomputable section

open Set MeasureTheory MeasureTheory.Measure InnerProductSpace
open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

def orthogonalFramesAct {n d : ℕ} (u : OrthogonalFrame n) (f : Fin d → Hilb ℝ n) :
    Fin d → Hilb ℝ n := orthogonalFrameAction u ∘ f

theorem continuous_orthogonalFramesAct {n d : ℕ} : Continuous
    (Function.uncurry (orthogonalFramesAct (n := n) (d := d))) := by
  apply continuous_pi
  intro i
  let P := OrthogonalFrame n × (Fin d → Hilb ℝ n)
  let F (p : P) (j : Fin n) := ∑ k : Fin n, p.1.val j k * p.2 i k
  have hval : Continuous (fun u : OrthogonalFrame n => (u.val : Matrix (Fin n) (Fin n) ℝ)) :=
    continuous_subtype_val
  have hF : Continuous F := by
    refine continuous_pi fun j => continuous_finsetSum Finset.univ fun k _ => ?_
    have hentry : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A j k) :=
      (continuous_apply k).comp (continuous_apply j)
    have hfirst : Continuous (fun p : P => p.1.val j k) :=
      hentry.comp (hval.comp continuous_fst)
    have hsecond : Continuous (fun p : P => p.2 i k) :=
      (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) k).comp
        ((continuous_apply i).comp continuous_snd)
    exact hfirst.mul hsecond
  have heq : (fun p : P => orthogonalFramesAct p.1 p.2 i) =
      (WithLp.toLp 2) ∘ F := rfl
  change Continuous (fun p : P => orthogonalFramesAct p.1 p.2 i)
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp hF

theorem orthogonalFramesAct_mul {n d : ℕ} (u v : OrthogonalFrame n) (f : Fin d → Hilb ℝ n) :
    orthogonalFramesAct u (orthogonalFramesAct v f) = orthogonalFramesAct (u * v) f := by
  funext i
  change orthogonalFrameAction u (orthogonalFrameAction v (f i)) = orthogonalFrameAction (u * v) (f i)
  rw [map_mul]
  rfl

theorem exists_orthogonalFrameAction_eq {n d : ℕ} (e : Fin d ↪ Fin n) (f : Fin d → Hilb ℝ n)
    (hf : Orthonormal ℝ f) : ∃ u : OrthogonalFrame n,
      orthogonalFramesAct u (fun i => unitVec ℝ (e i)) = f := by
  classical
  let f₀ : Fin n → Hilb ℝ n := Function.extend e f (fun _ => 0)
  have hf₀ (i : Fin d) : f₀ (e i) = f i := e.injective.extend_apply f _ i
  have hrest : (range e).domRestrict f₀ = f ∘ e.toEquivRange.symm := by
    funext j
    rw [Function.comp_apply, ← hf₀ (e.toEquivRange.symm j)]
    exact congrArg f₀ (congrArg Subtype.val (e.toEquivRange.apply_symm_apply j)).symm
  have horth : Orthonormal ℝ ((range e).domRestrict f₀) := by
    rw [hrest]
    exact hf.comp _ e.toEquivRange.symm.injective
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ (Hilb ℝ n) = Fintype.card (Fin n) by simp) horth
  refine ⟨orthogonalFrameAction.symm b.repr.symm, ?_⟩
  funext i
  change orthogonalFrameAction (orthogonalFrameAction.symm b.repr.symm) (unitVec ℝ (e i)) = f i
  rw [MulEquiv.apply_symm_apply]
  change b.repr.symm (EuclideanSpace.single (e i) 1) = f i
  rw [b.repr_symm_single, hb (e i) (mem_range_self _), hf₀]

theorem isClosed_orthonormal_hilbert_family {n d : ℕ} :
    IsClosed {f : Fin d → Hilb ℝ n | Orthonormal ℝ f} := by
  have heq : {f : Fin d → Hilb ℝ n | Orthonormal ℝ f} =
      ⋂ i : Fin d, ⋂ j : Fin d, {f : Fin d → Hilb ℝ n |
        ⟪f i, f j⟫_ℝ = if i = j then 1 else 0} := by
    ext f
    simp [orthonormal_iff_ite]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const

/-- Gram-Schmidt gives the Haar law of the indicated columns from an invariant
input distribution supported on linearly independent tuples. -/
theorem gramSchmidtNormed_map_eq_orthogonalHaar {n d : ℕ} (e : Fin d ↪ Fin n)
    (ν : Measure (Fin d → Hilb ℝ n)) [IsProbabilityMeasure ν]
    (hν : ∀ u, ν.map (orthogonalFramesAct (d := d) u) = ν)
    (hfull : ∀ᵐ f ∂ν, LinearIndependent ℝ f) :
    ν.map (gramSchmidtNormed ℝ) = (orthogonalHaar n).map
      (fun u => orthogonalFramesAct u (fun i => unitVec ℝ (e i))) := by
  let g := gramSchmidtNormed ℝ (E := Hilb ℝ n) (ι := Fin d)
  change ν.map g = _
  have hg : Measurable g := measurable_gramSchmidtNormed
  have hprob : IsProbabilityMeasure (ν.map g) := ⟨by rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine invariant_probability_eq_orbit_law (orthogonalHaar n) (ν.map g) orthogonalFramesAct
    continuous_orthogonalFramesAct.measurable orthogonalFramesAct_mul _ ?_ ?_
  · intro u
    have hu : Measurable (orthogonalFramesAct (d := d) u) :=
      (continuous_orthogonalFramesAct (d := d)).measurable.of_uncurry_left
    rw [Measure.map_map hu hg, show orthogonalFramesAct u ∘ g = g ∘ orthogonalFramesAct u from
      funext fun f => (gramSchmidtNormed_comp_isometry (orthogonalFrameAction u) f).symm,
      ← Measure.map_map hg hu, hν]
  · have h : ∀ᵐ f ∂ν.map g, Orthonormal ℝ f := by
      rw [ae_map_iff hg.aemeasurable isClosed_orthonormal_hilbert_family.measurableSet]
      filter_upwards [hfull] with f hf
      exact gramSchmidtNormed_orthonormal hf
    filter_upwards [h] with f hf
    exact exists_orthogonalFrameAction_eq e _ hf

end ScalarPlusNuclear.Proofs
