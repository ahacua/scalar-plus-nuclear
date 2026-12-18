import ScalarPlusNuclear.Proofs.TensorExtension

noncomputable section

namespace ScalarPlusNuclear.Proofs

open scoped BigOperators

variable {N : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Pair each table column with the corresponding value of an extension. -/
def operatorTableFunctional (U : Submodule ℝ (Coordinates N))
    (L : Coordinates N →ₗ[ℝ] Y) : operatorTables U Y →ₗ[ℝ] ℝ where
  toFun z := ∑ i, (z.val i) (L (Pi.single i (1 : ℝ)))
  map_add' z w := by
    change (∑ i, (z.val i + w.val i) (L (Pi.single i (1 : ℝ)))) = _
    simp only [add_apply, Finset.sum_add_distrib]
  map_smul' a z := by
    change (∑ i, (a • z.val i) (L (Pi.single i (1 : ℝ)))) = _
    simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rfl

theorem operatorTableFunctional_rankOne (U : Submodule ℝ (Coordinates N))
    (L : Coordinates N →ₗ[ℝ] Y) (u : U) (f : Dual ℝ Y) :
    operatorTableFunctional U L (operatorTable U u f) = f (L u.val) := by
  have hcoord : (∑ i : Fin N, u.val i • Pi.single i (1 : ℝ)) = u.val := by
    funext j
    simp [Pi.single_apply, Finset.sum_apply, Pi.smul_apply]
  calc
    _ = ∑ i, u.val i * f (L (Pi.single i (1 : ℝ))) := rfl
    _ = f (L (∑ i, u.val i • Pi.single i (1 : ℝ))) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = f (L u.val) := by rw [hcoord]

theorem operatorTableFunctional_bound (U : Submodule ℝ (Coordinates N))
    (L : Coordinates N →ₗ[ℝ] Y) {C : ℝ} (hL : ∀ x, ‖L x‖ ≤ C * meanL1 x)
    (z : operatorTables U Y) :
    |operatorTableFunctional U L z| ≤ (C / (N : ℝ)) * ∑ i, ‖z.val i‖ := by
  have hcol (i : Fin N) : ‖L (Pi.single i (1 : ℝ))‖ ≤ C / (N : ℝ) := by
    simpa only [meanL1_single_one, mul_one_div] using hL (Pi.single i (1 : ℝ))
  change |∑ i, (z.val i) (L (Pi.single i (1 : ℝ)))| ≤ _
  calc
    _ ≤ ∑ i, |(z.val i) (L (Pi.single i (1 : ℝ)))| := by
      simpa only [Real.norm_eq_abs] using
        norm_sum_le Finset.univ (fun i => (z.val i) (L (Pi.single i (1 : ℝ))))
    _ ≤ ∑ i, ‖z.val i‖ * (C / (N : ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Real.norm_eq_abs]
      exact ((z.val i).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hcol i) (norm_nonneg _))
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

/-- The frozen extension property is equivalent to the normalized table-functional bound. -/
theorem acBlock_extension_iff_table_functional {N' : ℕ}
    (U : Submodule ℝ (Coordinates N)) (V : Submodule ℝ (Coordinates N'))
    {M : ℝ} (hM : 0 ≤ M) :
    ACBlock.extension U V M ↔
      ∀ (T : U →ₗ[ℝ] V) (c : ℝ), 0 ≤ c →
        (∀ u : U, ‖T u‖ ≤ c * meanL1 u.val) →
        ∃ F : operatorTables U V →ₗ[ℝ] ℝ,
          (∀ u f, F (operatorTable U u f) = f (T u)) ∧
          ∀ z : operatorTables U V, |F z| ≤ (M * c / (N : ℝ)) * ∑ i, ‖z.val i‖ := by
  constructor
  · intro h T c hc hT
    obtain ⟨L, hLT, hL⟩ := h T c hc hT
    refine ⟨operatorTableFunctional U L, fun u f => ?_, operatorTableFunctional_bound U L hL⟩
    rw [operatorTableFunctional_rankOne, hLT]
  · intro h T c hc hT
    obtain ⟨F, hFT, hF⟩ := h T c hc hT
    exact operator_extension_of_table_functional U T (mul_nonneg hM hc) F hFT hF

end ScalarPlusNuclear.Proofs
