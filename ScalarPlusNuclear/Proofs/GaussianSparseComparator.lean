import ScalarPlusNuclear.Proofs.GaussianRowDotLaw
import ScalarPlusNuclear.Proofs.SparseGaussianWidth
import ScalarPlusNuclear.Proofs.GaussianKashinNet
import ScalarPlusNuclear.Proofs.WishartMatrixAlgebra
import ScalarPlusNuclear.Proofs.GaussianSupportPositivePart

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal

namespace ScalarPlusNuclear.Proofs

theorem frobeniusEncode_mul_right_contraction {n m : ℕ}
    (Q : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ) (hP : Pᵀ = P)
    (hcontract : ∀ x : Fin m → ℝ, ∑ i, (P *ᵥ x) i ^ 2 ≤ ∑ i, x i ^ 2) :
    ‖frobeniusEncode (Q * P)‖ ≤ ‖frobeniusEncode Q‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frobeniusEncode_norm_sq, frobeniusEncode_norm_sq Q]
  apply Finset.sum_le_sum
  intro i _
  have happly (j : Fin m) : (Q * P) i j = (P *ᵥ Q i) j := by
    simp only [mul_apply, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => by
      have hp : P k j = P j k := congrFun (congrFun hP j) k
      rw [hp, mul_comm]
  simpa only [happly] using hcontract (Q i)

def gaussianRightProduct {n k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ)
    (A : EuclideanMatrix n k) : EuclideanMatrix n m :=
  frobeniusEncode (frobeniusDecode A * B)

theorem gaussianRightProduct_apply {n k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ)
    (A : EuclideanMatrix n k) (i : Fin n) (j : Fin m) :
    gaussianRightProduct B A (i,j) = ∑ l : Fin k, A (i,l) * B l j := rfl

theorem gaussianRightProduct_inner {n k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ)
    (A : EuclideanMatrix n k) (E : Matrix (Fin n) (Fin m) ℝ) :
    ⟪A, frobeniusEncode (E * Bᵀ)⟫_ℝ = ⟪gaussianRightProduct B A, frobeniusEncode E⟫_ℝ := by
  simpa only [frobeniusEncode_decode, gaussianRightProduct] using
    inner_frobeniusEncode_mul_transpose (frobeniusDecode A) E B

theorem gaussianMatrixApply_frobeniusEncode_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : Hilb ℝ m) (i : Fin n) : gaussianMatrixApply (frobeniusEncode A) x i =
      (A *ᵥ WithLp.ofLp x) i := by
  rw [gaussianMatrixApply_eq_rowDot, gaussianRowDotMap_apply]
  rfl

theorem gaussianMatrixApply_frobeniusEncode_norm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    ‖gaussianMatrixApply (frobeniusEncode A)‖ = ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  congr 1
  ext x i
  rw [gaussianMatrixApply_frobeniusEncode_apply]
  rfl

/-- The comparison process obtained by right multiplication of an independent
Gaussian array has uniformly small expected width excess. -/
theorem integral_gaussianRightProduct_width_posPart_le {n k m s : ℕ}
    (hn : 0 < n) (B : Matrix (Fin k) (Fin m) ℝ) {δ C : ℝ}
    (hs : (s : ℝ) / n ≤ δ) (hB : ‖frobeniusEncode B‖ ^ 2 ≤ C) :
    let μ := stdGaussian (EuclideanMatrix n k)
    let T := Real.sqrt (Real.sqrt δ * Real.sqrt (standardGaussianEvenMoment 2) * C)
    let f := fun A : EuclideanMatrix n k => max 0 (sparseGaussianWidth s (gaussianRightProduct B A) - T)
    Integrable f μ ∧ (∫ A, f A ∂μ) ≤ Real.sqrt (Real.sqrt δ) * (m : ℝ) *
      Real.sqrt (Real.sqrt (Real.sqrt (standardGaussianEvenMoment 4 * C ^ 4 / (n : ℝ)))) := by
  let Y := gaussianRightProduct (n := n) B
  let u (j : Fin m) : Hilb ℝ k := euclideanColumn (frobeniusEncode B) j
  let v (j : Fin m) := ‖u j‖₊ ^ 2
  let μ := stdGaussian (EuclideanMatrix n k)
  let T := Real.sqrt (Real.sqrt δ * Real.sqrt (standardGaussianEvenMoment 2) * C)
  let f (A : EuclideanMatrix n k) := max 0 (sparseGaussianWidth s (Y A) - T)
  have hsum : (∑ j, (v j : ℝ)) ≤ C := by
    simpa only [v, u, NNReal.coe_pow, coe_nnnorm, ← euclideanMatrix_norm_sq_columns] using hB
  have hY (i : Fin n) (j : Fin m) : HasLaw (fun A => Y A (i,j)) (gaussianReal 0 (v j)) μ :=
    stdGaussian_rowDot_hasLaw (u j) i
  have hi (j : Fin m) : iIndepFun (fun i A => Y A (i,j)) μ := stdGaussian_rowDot_iIndepFun (u j)
  have hμ := integral_sparseGaussianWidth_posPart_le (s := s) hn v hY hi
  have hT : sparseGaussianThreshold n s v ≤ T := sparseGaussianThreshold_le v hs hsum
  have hpt (A : EuclideanMatrix n k) : f A ≤
      max 0 (sparseGaussianWidth s (Y A) - sparseGaussianThreshold n s v) :=
    max_le_max le_rfl (sub_le_sub_left hT _)
  have hfm : Measurable f := by
    dsimp only [f, sparseGaussianWidth]
    simp_rw [Y, gaussianRightProduct_apply]
    fun_prop
  have hf : Integrable f μ := hμ.1.mono' hfm.aestronglyMeasurable (ae_of_all _ fun A => by
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact hpt A)
  exact ⟨hf, (integral_mono hf hμ.1 hpt).trans
    (hμ.2.trans (sparseGaussianWidth_excess_bound_le v hs hsum))⟩

/-- The expected shifted support maximum is controlled at any nonnegative
scale by the width above its deterministic threshold. -/
theorem integral_gaussianRightProduct_finiteSupportPositivePart_le {ι : Type} [Fintype ι]
    {n k m s : ℕ} (hn : 0 < n) (B : Matrix (Fin k) (Fin m) ℝ) {δ C : ℝ}
    (hs : (s : ℝ) / n ≤ δ) (hB : ‖frobeniusEncode B‖ ^ 2 ≤ C)
    (E : ι → Matrix (Fin n) (Fin m) ℝ) (hE : ∀ i, ‖frobeniusEncode (E i)‖ ≤ 1)
    (hsparse : ∀ i j, (Finset.univ.filter (fun l => E i l j ≠ 0)).card ≤ s)
    {t : ℝ} (ht : 0 ≤ t) (a : ℝ) :
    let μ := stdGaussian (EuclideanMatrix n k)
    let T := Real.sqrt (Real.sqrt δ * Real.sqrt (standardGaussianEvenMoment 2) * C)
    let R := Real.sqrt (Real.sqrt δ) * (m : ℝ) *
      Real.sqrt (Real.sqrt (Real.sqrt (standardGaussianEvenMoment 4 * C ^ 4 / (n : ℝ))))
    (∫ A, finiteSupportPositivePart (fun i : ι => t • frobeniusEncode (E i)) a
      (gaussianRightProduct B A) ∂μ) ≤ (t * Real.sqrt n) * R + max 0 ((t * Real.sqrt n) * T - a) := by
  intro μ T R
  let F (A : EuclideanMatrix n k) :=
    finiteSupportPositivePart (fun i : ι => t • frobeniusEncode (E i)) a (gaussianRightProduct B A)
  let W (A : EuclideanMatrix n k) := sparseGaussianWidth s (gaussianRightProduct B A)
  let S := t * Real.sqrt (n : ℝ)
  let b := max 0 (S * T - a)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hn' : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn)
  have hW := integral_gaussianRightProduct_width_posPart_le hn B hs hB
  change Integrable (fun A => max 0 (W A - T)) μ ∧ (∫ A, max 0 (W A - T) ∂μ) ≤ R at hW
  have hpoint (A : EuclideanMatrix n k) : F A ≤ S * max 0 (W A - T) + b := by
    apply finiteSupportPositivePart_le _ _ _ (by positivity)
    intro i
    have hpair := sparseGaussianWidth_pairing_le (gaussianRightProduct B A)
      (frobeniusEncode (E i)) (hsparse i)
    have hi : ⟪frobeniusEncode (E i), gaussianRightProduct B A⟫_ℝ ≤ W A * Real.sqrt n := by
      apply (div_le_iff₀ hn').1
      rw [real_inner_comm]
      exact (div_le_div_of_nonneg_right (le_abs_self _) hn'.le).trans
        (hpair.trans (mul_le_of_le_one_left (sparseGaussianWidth_nonneg _ _) (hE i)))
    calc
      _ ≤ S * W A - a := by
        rw [real_inner_smul_left]
        nlinarith only [mul_le_mul_of_nonneg_left hi ht, show S = t * Real.sqrt n from rfl]
      _ = S * (W A - T) + (S * T - a) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hS) (le_max_right _ _)
  have hG : Continuous (gaussianRightProduct (n := n) B) := by
    refine continuous_frobeniusEncode.comp ?_
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun A : EuclideanMatrix n k => ∑ l : Fin k, A (i,l) * B l j)
    fun_prop
  have hEnv : Integrable (fun A => S * max 0 (W A - T) + b) μ :=
    (hW.1.const_mul S).add (integrable_const b)
  have hF : Integrable F μ := hEnv.mono'
    (((continuous_finiteSupportPositivePart _ _).comp hG).aestronglyMeasurable)
    (ae_of_all _ fun A => by
      rw [Real.norm_of_nonneg (finiteSupportPositivePart_nonneg _ _ _)]
      exact hpoint A)
  calc
    (∫ A, F A ∂μ) ≤ ∫ A, S * max 0 (W A - T) + b ∂μ := integral_mono hF hEnv hpoint
    _ = S * (∫ A, max 0 (W A - T) ∂μ) + b := by
      rw [integral_add (hW.1.const_mul S) (integrable_const b), integral_const_mul]
      simp [μ]
    _ ≤ S * R + b := add_le_add (mul_le_mul_of_nonneg_left hW.2 hS) le_rfl

end ScalarPlusNuclear.Proofs
