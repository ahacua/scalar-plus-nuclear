import ScalarPlusNuclear.Proofs.ProjectiveRowExtension

noncomputable section

open scoped BigOperators

namespace ScalarPlusNuclear.Proofs

variable {N m : ℕ}

/-- One coordinate of the inclusion of a subspace into a finite sup-norm space. -/
def coordEval (V : Submodule ℝ (Coordinates m)) (j : Fin m) : Dual ℝ V :=
  (ContinuousLinearMap.proj j).comp V.subtypeL

theorem coordEval_norm_le_one (V : Submodule ℝ (Coordinates m)) (j : Fin m) :
    ‖coordEval V j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖v.val j‖ ≤ 1 * ‖v.val‖
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg v.val)).mp le_rfl j

private def operatorTableLinear (U : Submodule ℝ (Coordinates N))
    (V : Submodule ℝ (Coordinates m)) (f : Dual ℝ V) :
    U →ₗ[ℝ] operatorTables U V where
  toFun u := operatorTable U u f
  map_add' u v := by
    apply Subtype.ext
    funext i
    exact add_smul (u.val i) (v.val i) f
  map_smul' a u := by
    apply Subtype.ext
    funext i
    exact mul_smul a (u.val i) f

/-- Pair each column of a source matrix with the corresponding target coordinate. -/
def matrixColumnLift (U : Submodule ℝ (Coordinates N)) (V : Submodule ℝ (Coordinates m)) :
    (Fin m → U) →ₗ[ℝ] operatorTables U V :=
  ∑ j, (operatorTableLinear U V (coordEval V j)).comp (LinearMap.proj j)

theorem matrixColumnLift_apply (U : Submodule ℝ (Coordinates N))
    (V : Submodule ℝ (Coordinates m)) (u : Fin m → U) :
    matrixColumnLift U V u = ∑ j, operatorTable U (u j) (coordEval V j) := by
  simp only [matrixColumnLift, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rfl

private theorem dual_eq_sum_coordEval (V : Submodule ℝ (Coordinates m)) (f : Dual ℝ V) :
    ∃ a : Fin m → ℝ, f = ∑ j, a j • coordEval V j := by
  obtain ⟨L, hL⟩ := f.toLinearMap.exists_extend
  let a (j : Fin m) := L (Pi.single j (1 : ℝ))
  refine ⟨a, ?_⟩
  ext v
  have hx : (∑ j : Fin m, v.val j • Pi.single j (1 : ℝ)) = v.val := by
    funext j
    simp [Pi.single_apply, Finset.sum_apply, Pi.smul_apply]
  calc
    f v = L v.val := (DFunLike.congr_fun hL v).symm
    _ = L (∑ j, v.val j • Pi.single j (1 : ℝ)) := congrArg L hx.symm
    _ = (∑ j, a j • coordEval V j) v := by
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem matrixColumnLift_surjective (U : Submodule ℝ (Coordinates N))
    (V : Submodule ℝ (Coordinates m)) : Function.Surjective (matrixColumnLift U V) := by
  have hspan : operatorTables U V ≤
      (LinearMap.range (matrixColumnLift U V)).map (operatorTables U V).subtype := by
    apply Submodule.span_le.2
    rintro _ ⟨u, f, rfl⟩
    obtain ⟨a, ha⟩ := dual_eq_sum_coordEval V f
    refine ⟨operatorTable U u f, ⟨fun j => a j • u, ?_⟩, rfl⟩
    apply Subtype.ext
    funext i
    change (operatorTables U V).subtype (matrixColumnLift U V (fun j => a j • u)) i =
      u.val i • f
    rw [matrixColumnLift_apply, map_sum, Finset.sum_apply]
    change (∑ j, (a j * u.val i) • coordEval V j) = u.val i • f
    rw [ha, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, mul_comm]
  intro z
  obtain ⟨w, ⟨u, hu⟩, hw⟩ := hspan z.prop
  exact ⟨u, hu.trans (Subtype.ext hw)⟩

/-- A uniform bound on the cost of lifting finite tables to matrix columns
implies the frozen operator extension property. -/
theorem acBlock_extension_of_matrix_column_lifts (U : Submodule ℝ (Coordinates N))
    (V : Submodule ℝ (Coordinates m)) {M : ℝ} (hM : 0 ≤ M)
    (hlift : ∀ (z : operatorTables U V) (ε : ℝ), 0 < ε →
      ∃ u : Fin m → U, matrixColumnLift U V u = z ∧
        ∑ j, meanL1 (u j).val ≤ (M / (N : ℝ)) * (∑ i, ‖z.val i‖) + ε) :
    ACBlock.extension U V M := by
  apply acBlock_extension_of_approximate_projective_row_decomposition U V hM
  intro z ε hε
  obtain ⟨u, hu, hcost⟩ := hlift z ε hε
  refine ⟨m, u, coordEval V, ?_, ?_⟩
  · simpa only [matrixColumnLift_apply] using hu.symm
  · refine (Finset.sum_le_sum fun j _ => ?_).trans hcost
    exact mul_le_of_le_one_right (meanL1_nonneg _) (coordEval_norm_le_one V j)

end ScalarPlusNuclear.Proofs
