import ScalarPlusNuclear.Proofs.KashinRestriction
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {ι κ Z : Type} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem count_large_entries_mul_le_sum {ι : Type} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (ζ : ℝ) (s : Finset ι) :
    ((s.filter fun i => ζ < f i).card : ℝ) * ζ ≤ ∑ i, f i := by
  classical
  calc
    _ = ∑ _ ∈ s.filter (fun i => ζ < f i), ζ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s.filter (fun i => ζ < f i), f i :=
      Finset.sum_le_sum fun _ hi => (Finset.mem_filter.mp hi).2.le
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hf i

theorem sparse_matrix_retained_row {m n : ℕ} (E : Fin m → Fin n → ℝ)
    (ζ τ : ℝ) (s : Finset (Fin n)) (i : Fin m)
    (hrow : (∑ j, |E i j|) ≤ (n : ℝ) * τ) :
    ((s.filter fun j => ζ < |E i j|).card : ℝ) * ζ ≤ (n : ℝ) * τ :=
  (count_large_entries_mul_le_sum (fun j => |E i j|) (fun _ => abs_nonneg _) ζ s).trans hrow

theorem sparse_matrix_retained_column {m n : ℕ} (E : Fin m → Fin n → ℝ)
    (ζ τ : ℝ) (s : Finset (Fin m)) (j : Fin n)
    (hcol : (∑ i, |E i j|) ≤ (m : ℝ) * τ) :
    ((s.filter fun i => ζ < |E i j|).card : ℝ) * ζ ≤ (m : ℝ) * τ :=
  (count_large_entries_mul_le_sum (fun i => |E i j|) (fun _ => abs_nonneg _) ζ s).trans hcol

def largeMatrixPart (E : EuclideanSpace ℝ (ι × κ)) (ζ : ℝ) : EuclideanSpace ℝ (ι × κ) :=
  WithLp.toLp 2 (fun p => if ζ < |E p| then E p else 0)

def boundedMatrixPart (E : EuclideanSpace ℝ (ι × κ)) (ζ : ℝ) : EuclideanSpace ℝ (ι × κ) :=
  WithLp.toLp 2 (fun p => if ζ < |E p| then 0 else E p)

omit [Fintype ι] [Fintype κ] in
theorem largeMatrixPart_add_boundedMatrixPart (E : EuclideanSpace ℝ (ι × κ)) (ζ : ℝ) :
    largeMatrixPart E ζ + boundedMatrixPart E ζ = E := by
  ext p
  change (if ζ < |E p| then E p else 0) + (if ζ < |E p| then 0 else E p) = E p
  split <;> simp_all

theorem boundedMatrixPart_norm_le (E : EuclideanSpace ℝ (ι × κ)) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    ‖boundedMatrixPart E ζ‖ ≤ Real.sqrt (Fintype.card (ι × κ) : ℝ) * ζ := by
  rw [EuclideanSpace.norm_eq]
  calc
    _ ≤ Real.sqrt (∑ _ : ι × κ, ζ ^ 2) := by
      apply Real.sqrt_le_sqrt (Finset.sum_le_sum fun p _ => ?_)
      apply pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      change ‖(if ζ < |E p| then 0 else E p)‖ ≤ ζ
      by_cases hp : ζ < |E p|
      · simpa [hp] using hζ
      · simpa [hp, Real.norm_eq_abs] using (not_lt.mp hp)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hζ]

/-- A matrix in the kernel of a contraction is small if the contraction
is bounded below on its sparse large-entry part. -/
theorem norm_le_of_sparse_matrix_kernel (T : EuclideanSpace ℝ (ι × κ) →L[ℝ] Z)
    (hT : ‖T‖ ≤ 1) (E : EuclideanSpace ℝ (ι × κ)) (hE : T E = 0)
    {γ ζ : ℝ} (hγ : 0 < γ) (hζ : 0 ≤ ζ)
    (hlower : γ * ‖largeMatrixPart E ζ‖ ≤ ‖T (largeMatrixPart E ζ)‖) :
    ‖E‖ ≤ (1 + γ⁻¹) * (Real.sqrt (Fintype.card (ι × κ) : ℝ) * ζ) := by
  let L := largeMatrixPart E ζ
  let B := boundedMatrixPart E ζ
  have he : L + B = E := largeMatrixPart_add_boundedMatrixPart E ζ
  have hz : T L + T B = 0 := by rw [← map_add, he, hE]
  have hs : T L = -T B := eq_neg_of_add_eq_zero_left hz
  have hl : ‖L‖ ≤ γ⁻¹ * ‖B‖ := by
    rw [← div_eq_inv_mul, le_div_iff₀ hγ, mul_comm]
    exact hlower.trans (by rw [hs, norm_neg]; simpa only [one_mul] using T.le_of_opNorm_le hT B)
  calc
    ‖E‖ = ‖L + B‖ := congrArg norm he.symm
    _ ≤ ‖L‖ + ‖B‖ := norm_add_le _ _
    _ ≤ γ⁻¹ * ‖B‖ + ‖B‖ := add_le_add hl le_rfl
    _ = (1 + γ⁻¹) * ‖B‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (boundedMatrixPart_norm_le E hζ) (by positivity)

end ScalarPlusNuclear.Proofs
