import ScalarPlusNuclear.Proofs.HilbertPowers
import ScalarPlusNuclear.Proofs.HilbertColumnBounds
import ScalarPlusNuclear.Proofs.HilbertSchmidtCompact
import ScalarPlusNuclear.Proofs.CompactGeneralizedEigenspaces

noncomputable section

open scoped InnerProductSpace
open Finset Module.End

namespace ScalarPlusNuclear.Proofs

abbrev NonzeroComplex := {z : ℂ // z ≠ 0}

/-- The diagonal data of invariant flags for one finite set of nonzero eigenvalues. -/
structure HilbertSpectralDiagonals {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : List (Operators ℂ H)) (s : Finset NonzeroComplex) where
  n : ℕ
  label : Fin n → NonzeroComplex
  label_mem : ∀ i, label i ∈ s
  input : Fin R.length → Fin n → H
  output : Fin R.length → Fin n → H
  orthonormal_input : ∀ j, Orthonormal ℂ (input j)
  unit_output : ∀ j i, ‖output j i‖ = 1
  label_eq : ∀ i, (label i : ℂ) = ∏ j, ⟪output j i, R.get j (input j i)⟫_ℂ
  multiplicity : ∀ z ∈ s, (Finset.univ.filter fun i => label i = z).card =
    Module.finrank ℂ (maxGenEigenspace R.prod.toLinearMap z.val)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem HilbertSpectralDiagonals.sum_with_multiplicity {R : List (Operators ℂ H)}
    {s : Finset NonzeroComplex} (d : HilbertSpectralDiagonals R s) (p : ℝ) :
    (∑ z ∈ s, (Module.finrank ℂ (maxGenEigenspace R.prod.toLinearMap z.val) : ℝ) * ‖z.val‖ ^ p) =
      ∑ i, ‖(d.label i : ℂ)‖ ^ p := by
  classical
  have hmap (i : Fin d.n) (_ : i ∈ (univ : Finset (Fin d.n))) : d.label i ∈ s := d.label_mem i
  rw [← Finset.sum_fiberwise_of_maps_to' hmap (fun z => ‖(z : ℂ)‖ ^ p)]
  apply Finset.sum_congr rfl
  intro z hz
  simp [← d.multiplicity z hz]

variable [CompleteSpace H]

theorem hilbertProduct_isCompact {ι : Type} (b : HilbertBasis ι ℂ H)
    (R : List (Operators ℂ H)) (hR : R ≠ [])
    (hS : ∀ S ∈ R, Summable fun i => ‖S (b i)‖ ^ 2) : IsCompactOperator R.prod := by
  cases R with
  | nil => exact (hR rfl).elim
  | cons U R =>
    rw [List.prod_cons]
    exact (hilbertSchmidt_isCompactOperator b U (hS U (List.mem_cons_self ..))).comp_clm R.prod

theorem hilbertProduct_eigenvaluesInLp_of_spectralDiagonals {ι : Type} (b : HilbertBasis ι ℂ H)
    (R : List (Operators ℂ H)) (hR : R ≠ [])
    (hS : ∀ S ∈ R, Summable fun i => ‖S (b i)‖ ^ 2)
    (hdiag : ∀ s, Nonempty (HilbertSpectralDiagonals R s)) :
    EigenvaluesInLp R.prod.toLinearMap (2 / (R.length : ℝ)) := by
  classical
  have hlen : 0 < R.length := List.length_pos_iff.mpr hR
  refine ⟨fun z hz => finiteDimensional_maxGenEigenspace_of_compact (hilbertProduct_isCompact b R hR hS) hz, ?_⟩
  let C : ℝ := ∑ j : Fin R.length, ∑' i, ‖R.get j (b i)‖ ^ 2
  apply summable_of_sum_le (c := C) (fun _ => by positivity)
  intro s
  obtain ⟨d⟩ := hdiag s
  let a (j : Fin R.length) (i : Fin d.n) := ⟪d.output j i, R.get j (d.input j i)⟫_ℂ
  have hC (j : Fin R.length) : (∑ i, ‖a j i‖ ^ 2) ≤ C := by
    calc
      _ ≤ ∑ i, ‖R.get j (d.input j i)‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have h := norm_inner_le_norm (𝕜 := ℂ) (d.output j i) (R.get j (d.input j i))
        rw [d.unit_output, one_mul] at h
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 h
      _ ≤ ∑' i, ‖R.get j (b i)‖ ^ 2 := hilbertSchmidt_sq_sum_le_of_orthonormal b b (R.get j)
        (hS _ (List.get_mem _ _)) (d.orthonormal_input j)
      _ ≤ C := Finset.single_le_sum (f := fun k => ∑' i, ‖R.get k (b i)‖ ^ 2)
        (fun _ _ => tsum_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)
  rw [d.sum_with_multiplicity]
  simp only [show ∀ i, (d.label i : ℂ) = ∏ j, a j i from d.label_eq]
  exact sum_rpow_norm_products_le hlen a C hC

/-- The invariant flag construction needed for the spectral bound on Hilbert products. -/
def HilbertProductDiagonalExistence : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ι : Type) (b : HilbertBasis ι ℂ H) (R : List (Operators ℂ H)),
    R ≠ [] → (∀ S ∈ R, Summable fun i => ‖S (b i)‖ ^ 2) →
    ∀ s : Finset NonzeroComplex, Nonempty (HilbertSpectralDiagonals R s)

theorem hilbertProductSpectrumEstimate_of_diagonals (h : HilbertProductDiagonalExistence) :
    HilbertProductSpectrumEstimate := by
  intro H _ _ _ ι b r hr R heq hR
  have hne : R ≠ [] := List.length_pos_iff.mp (heq.symm ▸ hr)
  simpa only [heq] using hilbertProduct_eigenvaluesInLp_of_spectralDiagonals b R hne hR
    (h H ι b R hne hR)

theorem lemma92_of_hilbertProductDiagonalExistence (h : HilbertProductDiagonalExistence) :
    ScalarPlusNuclear.Lemma92 :=
  lemma92_of_hilbertProductSpectrumEstimate (hilbertProductSpectrumEstimate_of_diagonals h)

end ScalarPlusNuclear.Proofs
