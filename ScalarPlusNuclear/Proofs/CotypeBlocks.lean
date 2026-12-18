import ScalarPlusNuclear.Proofs.QuotientLifting
import ScalarPlusNuclear.Proofs.GaussianRademacher

noncomputable section

open scoped InnerProductSpace BigOperators
open Filter Topology MeasureTheory ProbabilityTheory

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def gaussianSynthesis {d : ℕ} (x : Fin d → X) : Hilb ℝ d →L[ℝ] X :=
  ∑ i, (EuclideanSpace.proj i).smulRight (x i)

@[simp] theorem gaussianSynthesis_apply {d : ℕ} (x : Fin d → X) (g : Hilb ℝ d) :
    gaussianSynthesis x g = ∑ i, g i • x i := by simp [gaussianSynthesis, sum_apply]

@[simp] theorem gaussianSynthesis_unitVec {d : ℕ} (x : Fin d → X) (i : Fin d) :
    gaussianSynthesis x (unitVec ℝ i) = x i := by
  simp [gaussianSynthesis_apply, unitVec, PiLp.single_apply]

theorem gaussianSynthesis_norm_le {d : ℕ} (x : Fin d → X) :
    ‖gaussianSynthesis x‖ ≤ Real.sqrt (∑ i, ‖x i‖ ^ 2) := by
  refine (gaussianSynthesis x).opNorm_le_bound (Real.sqrt_nonneg _) fun y => ?_
  rw [gaussianSynthesis_apply, EuclideanSpace.norm_eq, mul_comm]
  calc
    ‖∑ i, y i • x i‖ ≤ ∑ i, ‖y i‖ * ‖x i‖ := by
      simpa only [norm_smul] using norm_sum_le Finset.univ (fun i => y i • x i)
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem gaussianMean_eq_synthesis {d : ℕ} (x : Fin d → X) :
    gaussianMean x = ∫ g : Hilb ℝ d, ‖gaussianSynthesis x g‖ ∂stdGaussian (Hilb ℝ d) := rfl

theorem synthesis_gaussian_test {d : ℕ} (x : Fin d → X) :
    (∃ L, LipschitzWith L (fun g : Hilb ℝ d => ‖gaussianSynthesis x g‖)) ∧
      ∀ a : ℝ, 0 ≤ a → ∀ g : Hilb ℝ d, ‖gaussianSynthesis x (a • g)‖ =
        a * ‖gaussianSynthesis x g‖ := by
  refine ⟨⟨_, lipschitzWith_one_norm.comp (gaussianSynthesis x).lipschitzWith⟩, ?_⟩
  intro a ha g
  rw [map_smul, norm_smul, Real.norm_of_nonneg ha]

private theorem row_eq_eval {d : ℕ} (b : ACBlock d) (t : Fin b.N) (i : Fin d) :
    b.row t i = b.I (unitVec ℝ i) t := by
  simpa [unitVec, EuclideanSpace.inner_single_left] using inner_row b (unitVec ℝ i) t

private theorem adjoint_coord {d : ℕ} (b : ACBlock d) (z : Coordinates b.N) (i : Fin d) :
    b.adjoint z i = (∑ t, b.row t i * z t) / b.N := by
  have h := inner_adjoint b (unitVec ℝ i) z
  rw [show ⟪unitVec ℝ i, b.adjoint z⟫_ℝ = b.adjoint z i by
    simp [unitVec, EuclideanSpace.inner_single_left]] at h
  rw [h, meanPair]
  simp only [← row_eq_eval]

/-- A bounded lift into the V component gives the primal estimate at one Gaussian frame. -/
theorem primal_cotype_block_bound {d : ℕ} (b : ACBlock d) (A : X →L[ℝ] b.V)
    (x : Fin d → X) :
    (∑ i, b.adjoint (A (x i)).val i) ≤
      ‖A‖ * b.rowAverage (fun g => ‖gaussianSynthesis x g‖) := by
  simp only [adjoint_coord, ← Finset.sum_div, ACBlock.rowAverage, ← mul_div_assoc, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ => ?_) (Nat.cast_nonneg b.N : 0 ≤ (b.N : ℝ))
  have h : (∑ i, b.row t i * (A (x i)).val t) = (A (gaussianSynthesis x (b.row t))).val t := by
    simp only [gaussianSynthesis_apply, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h]
  refine (le_abs_self _).trans ((?_: |(A (gaussianSynthesis x (b.row t))).val t| ≤
    ‖A (gaussianSynthesis x (b.row t))‖).trans (A.le_opNorm _))
  simpa only [Real.norm_eq_abs, Submodule.norm_coe] using norm_le_pi_norm (A (gaussianSynthesis x (b.row t))).val t

/-- A contractive coordinate operator transfers a fixed tuple of functionals to the dual frame. -/
theorem dual_cotype_block_bound {d : ℕ} (b : ACBlock d) (η : ℝ)
    (D : Hilb ℝ d →L[ℝ] X) (C : Coordinates b.N →ₗ[ℝ] X)
    (hC : ∀ y, ‖C y‖ ≤ meanL1 y) (hI : ∀ g, C (b.I g) = η • D g)
    (f : Fin d → Dual ℝ X) :
    η * (∑ i, f i (D (unitVec ℝ i))) ≤ b.rowAverage (fun g => ‖gaussianSynthesis f g‖) := by
  have h_expansion (i : Fin d) :
      b.I (unitVec ℝ i) = ∑ t, b.row t i • (Pi.single t 1 : Coordinates b.N) := by
    simp only [row_eq_eval]
    exact (coord_sum_single _).symm
  have heval i : η * f i (D (unitVec ℝ i)) = ∑ t, b.row t i *
      f i (C (Pi.single t 1)) := by
    calc
      _ = f i (C (b.I (unitVec ℝ i))) := by rw [hI, map_smul, smul_eq_mul]
      _ = _ := by simp only [h_expansion, map_sum, map_smul, smul_eq_mul]
  simp only [Finset.mul_sum, heval, ACBlock.rowAverage]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_le_sum fun t _ => ?_
  have h : (∑ i, b.row t i * f i (C (Pi.single t 1))) =
      gaussianSynthesis f (b.row t) (C (Pi.single t 1)) := by
    simp only [gaussianSynthesis_apply, sum_apply, smul_apply, smul_eq_mul]
  rw [h]
  let g := gaussianSynthesis f (b.row t)
  have ht : ‖C (Pi.single t 1)‖ ≤ 1 / b.N :=
    (hC _).trans_eq (meanL1_single_one t)
  exact ((le_abs_self _).trans ((g.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ht (norm_nonneg g)))).trans_eq (mul_one_div _ _)

end ScalarPlusNuclear.Proofs
