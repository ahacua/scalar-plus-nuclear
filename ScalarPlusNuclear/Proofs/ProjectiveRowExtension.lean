import ScalarPlusNuclear.Proofs.TensorExtensionEquiv

noncomputable section

open scoped BigOperators

namespace ScalarPlusNuclear.Proofs

/-- A uniform projective decomposition estimate for finite tables implies the frozen
extension property. The cost bound may be attained only up to an arbitrarily small error. -/
theorem acBlock_extension_of_approximate_projective_row_decomposition {N N' : ℕ}
    (U : Submodule ℝ (Coordinates N)) (V : Submodule ℝ (Coordinates N'))
    {M : ℝ} (hM : 0 ≤ M)
    (hdecomp : ∀ (z : operatorTables U V) (ε : ℝ), 0 < ε →
      ∃ (m : ℕ) (u : Fin m → U) (f : Fin m → Dual ℝ V),
        z = ∑ i, operatorTable U (u i) (f i) ∧
        ∑ i, meanL1 (u i).val * ‖f i‖ ≤ (M / (N : ℝ)) * (∑ j, ‖z.val j‖) + ε) :
    ACBlock.extension U V M := by
  refine (acBlock_extension_iff_table_functional U V hM).mpr ?_
  intro T c hc hT
  obtain ⟨L, hL⟩ := T.exists_extend
  have hL' (u : U) : L u.val = T u := DFunLike.congr_fun hL u
  let F := operatorTableFunctional U L
  have hF (u : U) (f : Dual ℝ V) : F (operatorTable U u f) = f (T u) := by
    change operatorTableFunctional U L (operatorTable U u f) = _
    rw [operatorTableFunctional_rankOne, hL']
  refine ⟨F, hF, fun z => le_of_forall_pos_le_add fun ε hε => ?_⟩
  have hden : 0 < c + 1 := by positivity
  let δ := ε / (c + 1)
  obtain ⟨m, u, f, hz, hcost⟩ := hdecomp z δ (div_pos hε hden)
  have hδ : c * δ ≤ ε := by
    dsimp [δ]
    rw [← mul_div_assoc, div_le_iff₀ hden]
    nlinarith
  have hFz : F z = ∑ i, f i (T (u i)) := by
    rw [hz, map_sum]
    exact Finset.sum_congr rfl (fun i _ => hF (u i) (f i))
  rw [hFz]
  calc
    _ ≤ ∑ i, |f i (T (u i))| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun i => f i (T (u i)))
    _ ≤ ∑ i, c * (meanL1 (u i).val * ‖f i‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Real.norm_eq_abs]
      calc
        _ ≤ ‖f i‖ * ‖T (u i)‖ := (f i).le_opNorm _
        _ ≤ ‖f i‖ * (c * meanL1 (u i).val) := mul_le_mul_of_nonneg_left (hT _) (norm_nonneg _)
        _ = _ := by ring
    _ = c * ∑ i, meanL1 (u i).val * ‖f i‖ := by rw [Finset.mul_sum]
    _ ≤ c * ((M / (N : ℝ)) * (∑ j, ‖z.val j‖) + δ) := mul_le_mul_of_nonneg_left hcost hc
    _ = (M * c / (N : ℝ)) * (∑ j, ‖z.val j‖) + c * δ := by ring
    _ ≤ _ := add_le_add le_rfl hδ

theorem acBlock_extension_of_projective_row_decomposition {N N' : ℕ}
    (U : Submodule ℝ (Coordinates N)) (V : Submodule ℝ (Coordinates N'))
    {M : ℝ} (hM : 0 ≤ M)
    (hdecomp : ∀ z : operatorTables U V,
      ∃ (m : ℕ) (u : Fin m → U) (f : Fin m → Dual ℝ V),
        z = ∑ i, operatorTable U (u i) (f i) ∧
        ∑ i, meanL1 (u i).val * ‖f i‖ ≤ (M / (N : ℝ)) * ∑ j, ‖z.val j‖) :
    ACBlock.extension U V M := by
  apply acBlock_extension_of_approximate_projective_row_decomposition U V hM
  intro z ε hε
  obtain ⟨m, u, f, hz, hcost⟩ := hdecomp z
  exact ⟨m, u, f, hz, hcost.trans (le_add_of_nonneg_right hε.le)⟩

end ScalarPlusNuclear.Proofs
