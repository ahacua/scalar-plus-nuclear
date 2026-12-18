import ScalarPlusNuclear.Proofs.CurrentSharpPowers

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The compact endomorphisms as a nonunital subalgebra. On spaces with the
scalar-plus-nuclear property this is the algebra of nuclear endomorphisms. -/
private def currentCompactEndomorphismAlgebra (𝕜 X : Type)
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    NonUnitalSubalgebra 𝕜 (Operators 𝕜 X) where
  toSubmodule := compactEndomorphisms 𝕜 X
  mul_mem' := fun hS _ => hS.comp_clm _

theorem currentFailureOfHUnitality_of_properSquares (hSquares : Current.ProperSquares 𝕜) :
    Current.FailureOfHUnitality 𝕜 := by
  intro X _ _ _ hX
  let A := currentCompactEndomorphismAlgebra 𝕜 X
  have hA (T : Operators 𝕜 X) : T ∈ A ↔ IsNuclear T :=
    (compact_approximable_nuclear hX.2 T).2
  refine ⟨A, hA, ?_⟩
  rintro ⟨d, hFaces, hSurj, _⟩
  let e : TensorPower 𝕜 1 A ≃ₗ[𝕜] A := PiTensorProduct.subsingletonEquiv (0 : Fin 1)
  let Q := Current.NuclearPower 𝕜 X 2
  have hProduct (S T : A) : (↑(S * T) : Operators 𝕜 X) ∈ Q := by
    apply Submodule.subset_span
    refine ⟨[(S : Operators 𝕜 X), (T : Operators 𝕜 X)], by simp, ?_, by simp⟩
    intro U hU
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl
    · exact (hA S).mp S.property
    · exact (hA T).mp T.property
  have hImage (z : TensorPower 𝕜 2 A) : (↑(e (d 0 z)) : Operators 𝕜 X) ∈ Q := by
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      rw [map_smul, map_smul]
      change c • ((e (d 0 (PiTensorProduct.tprod 𝕜 v)) : A) : Operators 𝕜 X) ∈ Q
      apply Q.smul_mem
      have h := hFaces 0 v
      change d 0 (PiTensorProduct.tprod 𝕜 v) =
        ∑ i : Fin 1, (-1 : 𝕜) ^ i.val • PiTensorProduct.tprod 𝕜 (Current.BarFace v i) at h
      rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul] at h
      have hEvaluate (w : Fin 1 → A) : e (PiTensorProduct.tprod 𝕜 w) = w 0 :=
        PiTensorProduct.subsingletonEquiv_apply_tprod _ _
      rw [h, hEvaluate]
      exact hProduct (v 0) (v 1)
    | add z w hz hw =>
      rw [map_add, map_add]
      exact Q.add_mem hz hw
  have hNotProper : Current.NuclearPower 𝕜 X 1 ≤ Q := by
    intro T hT
    have hn := (current_nuclearPower_mem_one_iff hX.2 T).mp hT
    let x : A := ⟨T, (hA T).mpr hn⟩
    obtain ⟨z, hz⟩ := hSurj (e.symm x)
    have h := hImage z
    rw [hz, e.apply_symm_apply] at h
    exact h
  exact (not_le_of_gt (hSquares X hX).2.2) hNotProper

theorem currentFailureOfHUnitalityReal : Current.FailureOfHUnitality ℝ :=
  currentFailureOfHUnitality_of_properSquares currentProperSquaresReal

theorem currentFailureOfHUnitalityComplex : Current.FailureOfHUnitality ℂ :=
  currentFailureOfHUnitality_of_properSquares currentProperSquaresComplex

end ScalarPlusNuclear.Proofs
