import ScalarPlusNuclear.Proofs.Blocks
import ScalarPlusNuclear.Proofs.BranchEstimates

noncomputable section

open Filter Topology

namespace ScalarPlusNuclear.Proofs

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem coordinate_trace_eq {N : ℕ} (A : Module.End ℝ (Coordinates N)) :
    LinearMap.trace ℝ (Coordinates N) A = ∑ t : Fin N, A (Pi.single t 1) t := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin N))]
  simp [Matrix.trace, Matrix.diag]

theorem adjoint_trace_identity {d : ℕ} {κ : ℝ} (b : ACBlock d) (hb : b.admissible κ)
    (D : Hilb ℝ d →L[ℝ] X) (T : X →L[ℝ] Y) (L : Y →L[ℝ] b.V)
    (C : Coordinates b.N →ₗ[ℝ] X) (η : ℝ)
    (hW : ∀ w ∈ b.W, C w = 0) (hI : ∀ x, C (b.I x) = η • D x) :
    let A := b.V.subtype.comp (L.toLinearMap.comp (T.toLinearMap.comp C))
    let H := (blockAdjointLinear b).comp
      (b.V.subtype.comp (L.toLinearMap.comp (T.toLinearMap.comp D.toLinearMap)))
    LinearMap.trace ℝ _ A = η * LinearMap.trace ℝ _ H := by
  dsimp only
  let A := b.V.subtype.comp (L.toLinearMap.comp (T.toLinearMap.comp C))
  let L₁ := (blockAdjointLinear b).comp A
  let H₁ := b.I.comp L₁
  let W₁ := (A - H₁).codRestrict b.W
    (fun x => block_sub_I_adjoint_mem_W b hb (L (T (C x))).property)
  have hAW : A - H₁ = b.W.subtype.comp W₁ := rfl
  have hW₁ : W₁.comp b.W.subtype = 0 := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    have hw := hW w.1 w.2
    change (A - H₁) w.1 = 0
    simp [A, H₁, L₁, hw]
  have htr : LinearMap.trace ℝ _ (A - H₁) = 0 := by
    rw [hAW, LinearMap.trace_comp_comm', hW₁, map_zero]
  change LinearMap.trace ℝ _ A = _
  rw [map_sub, sub_eq_zero] at htr
  rw [htr, LinearMap.trace_comp_comm']
  have hL₁ : L₁.comp b.I =
      η • ((blockAdjointLinear b).comp
        (b.V.subtype.comp (L.toLinearMap.comp (T.toLinearMap.comp D.toLinearMap)))) := by
    ext x
    simp [L₁, A, hI]
  rw [hL₁, map_smul, smul_eq_mul]

theorem coordinate_trace_bound {d : ℕ} (b : ACBlock d)
    (T : X →L[ℝ] Y) (L : Y →L[ℝ] b.V)
    (C : Coordinates b.N →ₗ[ℝ] X)
    (hC : ∀ z, ‖C z‖ ≤ meanL1 z) :
    |LinearMap.trace ℝ _ (b.V.subtype.comp (L.toLinearMap.comp (T.toLinearMap.comp C)))|
      ≤ ‖L‖ * ‖T‖ := by
  classical
  rw [coordinate_trace_eq]
  have hs (t : Fin b.N) : meanL1 (Pi.single t (1 : ℝ)) = 1 / (b.N : ℝ) := by
    simp [meanL1, Pi.single_apply, apply_ite abs]
  have hle (t : Fin b.N) :
      |((b.V.subtype.comp (L.toLinearMap.comp (T.toLinearMap.comp C))) (Pi.single t 1)) t|
      ≤ ‖L‖ * ‖T‖ * (1 / (b.N : ℝ)) := by
    let z : Coordinates b.N := Pi.single t 1
    calc
      |(L (T (C z))).val t| ≤ ‖L (T (C z))‖ := by
        change _ ≤ ‖(L (T (C z))).val‖
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (L (T (C z))).val t
      _ ≤ ‖L‖ * ‖T (C z)‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (‖T‖ * ‖C z‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg L)
      _ ≤ ‖L‖ * (‖T‖ * (1 / (b.N : ℝ))) := by
        gcongr
        exact (hC z).trans_eq (hs t)
      _ = _ := (mul_assoc _ _ _).symm
  calc
    |∑ t, ((b.V.subtype.comp (L.toLinearMap.comp (T.toLinearMap.comp C))) (Pi.single t 1)) t|
      ≤ ∑ t, |((b.V.subtype.comp (L.toLinearMap.comp (T.toLinearMap.comp C))) (Pi.single t 1)) t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin b.N, ‖L‖ * ‖T‖ * (1 / (b.N : ℝ)) :=
      Finset.sum_le_sum fun t _ => hle t
    _ = ‖L‖ * ‖T‖ := by
      have hn : (b.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b.positive.ne'
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

theorem quotient_coordinate_bounds {d : ℕ} {κ η : ℝ} (b : ACBlock d) (hb : b.admissible κ)
    (D : Hilb ℝ d →L[ℝ] X) (P Q : Submodule ℝ X) (h : QuotientStep η b D P Q) :
    ∃ C : Coordinates b.N →ₗ[ℝ] X, (∀ z, ‖C z‖ ≤ meanL1 z) ∧
      (∀ w ∈ b.W, C w = 0) ∧ (∀ x, C (b.I x) = η • D x) := by
  obtain ⟨_, _, C, _, hcompat, hnorm⟩ := h
  refine ⟨C, ?_, ?_, ?_⟩
  · intro z
    have hz := hnorm 0 P.zero_mem z
    rw [zero_add] at hz
    rw [hz]
    have hbelow : BddBelow (Set.range (fun v : b.V =>
        ‖(0 : X) - η • D (b.adjoint v.val)‖ + meanL1 (z + v.val))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨v, rfl⟩
      exact add_nonneg (norm_nonneg _) (div_nonneg
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _))
    refine (ciInf_le hbelow 0).trans_eq ?_
    have hadj : b.adjoint 0 = 0 := (blockAdjointLinear b).map_zero
    simp [hadj]
  · intro w hw
    rw [hcompat w (Submodule.mem_sup_left hw), block_adjoint_zero_on_W b hb hw, map_zero, smul_zero]
  · intro x
    rw [hcompat _ (Submodule.mem_sup_right (LinearMap.mem_range_self _ x)),
      block_adjoint_is_leftInverse b hb]

theorem traceBound_of_block_lifts {d : ℕ} {κ η B : ℝ} (hη : 0 < η)
    (b : ℕ → ACBlock d) (hb : ∀ j, (b j).admissible κ)
    (D : Hilb ℝ d →L[ℝ] X) (T : X →L[ℝ] Y) (F : Y →L[ℝ] Hilb ℝ d)
    (P Q : ℕ → Submodule ℝ X) (hStep : ∀ j, QuotientStep η (b j) D (P j) (Q j))
    (L : ∀ j, Y →L[ℝ] (b j).V) (hL : ∀ j, ‖L j‖ ≤ B)
    (hlim : ∀ y, Tendsto (fun j => (b j).adjoint (L j y).val) atTop (𝓝 (F y))) :
    TraceBound D T F (B / η) := by
  let τ := fun j => ∑ a : Fin d, (b j).adjoint (L j (T (D (unitVec ℝ a)))).val a
  have htend : Tendsto τ atTop (𝓝 (LinearMap.trace ℝ _ (F.comp (T.comp D)).toLinearMap)) := by
    rw [trace_eq_sum_coordinates]
    apply tendsto_finsetSum
    intro a _
    exact (EuclideanSpace.proj a).continuous.tendsto _ |>.comp (hlim _)
  apply le_of_tendsto (f := fun j => |τ j|) htend.abs
  apply Eventually.of_forall
  intro j
  obtain ⟨C, hC, hW, hI⟩ := quotient_coordinate_bounds (b j) (hb j) D (P j) (Q j) (hStep j)
  have h := coordinate_trace_bound (b j) T (L j) C hC
  rw [adjoint_trace_identity (b j) (hb j) D T (L j) C η hW hI, abs_mul, abs_of_pos hη] at h
  have heq : LinearMap.trace ℝ _
      ((blockAdjointLinear (b j)).comp ((b j).V.subtype.comp
        ((L j).toLinearMap.comp (T.toLinearMap.comp D.toLinearMap)))) = τ j := by
    let A := ((blockAdjointLinear (b j)).comp ((b j).V.subtype.comp
        ((L j).toLinearMap.comp (T.toLinearMap.comp D.toLinearMap))))
    let A' := LinearMap.toContinuousLinearMap A
    exact trace_eq_sum_coordinates A'
  rw [heq] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hη, mul_comm _ η]
  exact h.trans (mul_le_mul_of_nonneg_right (hL j) (norm_nonneg _))

end ScalarPlusNuclear.Proofs
