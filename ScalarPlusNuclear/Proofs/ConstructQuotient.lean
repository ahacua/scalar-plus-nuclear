import ScalarPlusNuclear.Proofs.Blocks
import ScalarPlusNuclear.Main
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Group.Quotient

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
/-- Realize a single quotient step on a finite-dimensional space with its normalized norm. -/
theorem exists_quotient_step [FiniteDimensional ℝ E] {d : ℕ} (b : ACBlock d)
    (D : Hilb ℝ d →L[ℝ] E) (hD : ‖D‖ ≤ 2) {κ η : ℝ}
    (hκ : 0 < κ) (hη : 0 ≤ η) (hsmall : 2 * η / κ ≤ 1) (hb : b.admissible κ) :
    ∃ (X : Space ℝ) (J : E →ₗᵢ[ℝ] X.carrier),
      FiniteDimensional ℝ X.carrier ∧
      QuotientStep η b (J.toContinuousLinearMap.comp D) (LinearMap.range J.toLinearMap) ⊤ := by
  let N := (b.N : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr b.positive
  let L := PiLp 1 (fun _ : Fin b.N => ℝ)
  let A := η • (D.toLinearMap.comp ((blockAdjointLinear b).comp b.V.subtype))
  let scale : Coordinates b.N ≃ₗ[ℝ] L :=
    (LinearEquiv.smulOfNeZero ℝ (Coordinates b.N) N⁻¹ (inv_ne_zero hN.ne')).trans
      (WithLp.linearEquiv 1 ℝ (Coordinates b.N)).symm
  let pack := (LinearEquiv.refl ℝ E).prodCongr scale |>.trans
    (WithLp.linearEquiv 1 ℝ (E × L)).symm
  have hpack (x : E) (y : Coordinates b.N) : ‖pack (x, y)‖ = ‖x‖ + meanL1 y := by
    rw [WithLp.prod_norm_eq_of_L1]
    change ‖x‖ + ‖scale y‖ = _
    rw [PiLp.norm_eq_of_L1, meanL1]
    congr 1
    have hscale (t : Fin b.N) : ‖scale y t‖ = |y t| / N := by
      change |N⁻¹ * y t| = _
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN.le), div_eq_inv_mul]
    simp only [hscale, ← Finset.sum_div, N]
  let R := pack.toLinearMap.comp (A.prod (-b.V.subtype))
  let G := LinearMap.range R
  let _ : FiniteDimensional ℝ G := LinearMap.finiteDimensional_range R
  let _ : IsClosed (G : Set (WithLp 1 (E × L))) := Submodule.closed_of_finiteDimensional G
  let F := WithLp 1 (E × L) ⧸ G
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let q : WithLp 1 (E × L) →ₗ[ℝ] F := G.mkQ
  let J₀ := q.comp (pack.toLinearMap.comp (LinearMap.inl ℝ E (Coordinates b.N)))
  let C := q.comp (pack.toLinearMap.comp (LinearMap.inr ℝ E (Coordinates b.N)))
  have hsum (x : E) (y : Coordinates b.N) : J₀ x + C y = q (pack (x, y)) := by
    change q (pack (x, 0)) + q (pack (0, y)) = _
    rw [← map_add, ← map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  have hnorm (x : E) (y : Coordinates b.N) :
      ‖q (pack (x, y))‖ = ⨅ v : b.V, ‖x - A v‖ + meanL1 (y + v.val) := by
    have hdist (v : b.V) :
        dist (pack (x, y)) (R v) = ‖x - A v‖ + meanL1 (y + v.val) := by
      change dist (pack (x, y)) (pack (A v, -v.val)) = _
      rw [dist_eq_norm, ← map_sub]
      exact hpack _ _ |>.trans (by simp only [sub_neg_eq_add])
    have hq : ‖q (pack (x, y))‖ = Metric.infDist (pack (x, y)) (G : Set _) :=
      QuotientAddGroup.norm_mk (pack (x, y))
    rw [hq, Metric.infDist_eq_iInf]
    have hn (v : b.V) : 0 ≤ ‖x - A v‖ + meanL1 (y + v.val) :=
      add_nonneg (norm_nonneg _) (div_nonneg
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _))
    let f := fun w : G => dist (pack (x, y)) w.val
    have hbelow : BddBelow (Set.range f) :=
      ⟨0, by rintro _ ⟨w, rfl⟩; exact dist_nonneg⟩
    apply le_antisymm
    · apply le_ciInf
      intro v
      rw [← hdist]
      exact ciInf_le hbelow ⟨R v, ⟨v, rfl⟩⟩
    · apply le_ciInf
      rintro ⟨z, v, rfl⟩
      rw [hdist]
      exact ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact hn v⟩ v
  have hA (v : b.V) : ‖A v‖ ≤ meanL1 v.val := by
    have hv := adjoint_le_meanL1_div b hb hκ v.property
    change ‖η • D (b.adjoint v.val)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hη]
    have hy : 0 ≤ meanL1 v.val :=
      div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
    calc
      η * ‖D (b.adjoint v.val)‖ ≤ η * (‖D‖ * ‖b.adjoint v.val‖) :=
        mul_le_mul_of_nonneg_left (D.le_opNorm _) hη
      _ ≤ η * (2 * (meanL1 v.val / κ)) := by gcongr
      _ = (2 * η / κ) * meanL1 v.val := by ring
      _ ≤ meanL1 v.val := mul_le_of_le_one_left hy hsmall
  have hJ₀ (x : E) : ‖J₀ x‖ = ‖x‖ := by
    change ‖q (pack (x, 0))‖ = _
    rw [hnorm]
    simp only [zero_add]
    apply le_antisymm
    · refine (ciInf_le ⟨0, ?_⟩ (0 : b.V)).trans_eq ?_
      · rintro _ ⟨v, rfl⟩
        exact (norm_nonneg _).trans ((hA v).trans (le_add_of_nonneg_left (norm_nonneg _)))
      · simp [meanL1]
    · apply le_ciInf
      intro v
      calc
        ‖x‖ = ‖x - A v + A v‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - A v‖ + ‖A v‖ := norm_add_le _ _
        _ ≤ ‖x - A v‖ + meanL1 v.val := add_le_add_right (hA v) _
  let J : E →ₗᵢ[ℝ] F := ⟨J₀, hJ₀⟩
  let X : Space ℝ := { carrier := F }
  refine ⟨X, J, inferInstance, ?_, ?_, C, ?_, ?_, ?_⟩
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right J.norm_toContinuousLinearMap_le (norm_nonneg D)).trans
        (by simpa using hD))
  · intro v
    exact ⟨D v, rfl⟩
  · symm
    apply eq_top_iff.mpr
    intro z _
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective G z
    obtain ⟨⟨x, y⟩, rfl⟩ := pack.surjective u
    change q (pack (x, y)) ∈ _
    rw [← hsum]
    exact Submodule.mem_sup.2 ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
  · intro v hv
    have hzero : q (R ⟨v, hv⟩) = 0 := (Submodule.Quotient.mk_eq_zero G).mpr ⟨_, rfl⟩
    change q (pack (A ⟨v, hv⟩, -v)) = 0 at hzero
    rw [← hsum, map_neg, ← sub_eq_add_neg, sub_eq_zero] at hzero
    change C v = η • J₀ (D (b.adjoint v))
    rw [← map_smul]
    exact hzero.symm
  · rintro z ⟨x, rfl⟩ y
    change ‖J₀ x + C y‖ = ⨅ v : b.V,
      ‖J₀ x - η • J₀ (D (b.adjoint v.val))‖ + meanL1 (y + v.val)
    rw [hsum, hnorm]
    simp only [← J₀.map_smul, ← map_sub, hJ₀]
    rfl

/-- A finite-dimensional Hilbert addition realizing the prescribed ℓ₁ norm. -/
theorem exists_hilbert_sum [FiniteDimensional ℝ E] (d : ℕ) :
    ∃ (X : Space ℝ) (I : E →ₗᵢ[ℝ] X.carrier) (J : Hilb ℝ d →ₗᵢ[ℝ] X.carrier),
      FiniteDimensional ℝ X.carrier ∧
      LinearMap.range I.toLinearMap ⊔ LinearMap.range J.toLinearMap = ⊤ ∧
      ∀ x h, ‖I x + J h‖ = ‖x‖ + ‖h‖ := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let H := Hilb ℝ d
  let X : Space ℝ := { carrier := WithLp 1 (E × H) }
  let B := (WithLp.linearEquiv 1 ℝ (E × H)).symm
  let I : E →ₗᵢ[ℝ] X.carrier :=
    { toLinearMap := B.toLinearMap.comp (LinearMap.inl ℝ E H)
      norm_map' := fun x => by
        change ‖WithLp.toLp 1 (x, (0 : H))‖ = ‖x‖
        rw [WithLp.prod_norm_eq_of_L1]
        simp }
  let J : H →ₗᵢ[ℝ] X.carrier :=
    { toLinearMap := B.toLinearMap.comp (LinearMap.inr ℝ E H)
      norm_map' := fun h => by
        change ‖WithLp.toLp 1 ((0 : E), h)‖ = ‖h‖
        rw [WithLp.prod_norm_eq_of_L1]
        simp }
  have hsum (x : E) (h : H) : I x + J h = B (x, h) := by
    change B (x, 0) + B (0, h) = _
    rw [← map_add]
    simp
  refine ⟨X, I, J, inferInstance, ?_, ?_⟩
  · apply eq_top_iff.mpr
    intro z _
    obtain ⟨⟨x, h⟩, rfl⟩ := B.surjective z
    rw [← hsum]
    exact Submodule.mem_sup.2 ⟨_, ⟨x, rfl⟩, _, ⟨h, rfl⟩, rfl⟩
  · intro x h
    rw [hsum]
    exact WithLp.prod_norm_eq_of_L1 _

end ScalarPlusNuclear.Proofs
