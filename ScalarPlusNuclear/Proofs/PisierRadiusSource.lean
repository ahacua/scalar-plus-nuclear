import ScalarPlusNuclear.Proofs.PisierLifting

noncomputable section

open scoped BigOperators

namespace ScalarPlusNuclear.Proofs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lift the sign coefficients separately at each radius and average their squared costs. -/
theorem finite_radius_source_lifting {C : ℝ} (hC : 0 ≤ C)
    (hcotype : ∀ (d : ℕ) (x : Fin d → E),
      Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ C * rademacherMean x)
    {d n : ℕ} (f : Fin d → Dual ℝ E) (a : Fin d → Fin n → ℝ)
    (ha : ∀ i : Fin d, (𝔼 s : Fin n, a i s ^ 2) = 1) :
    ∃ F : ((Fin d → Bool) × Fin n) → Dual ℝ E,
      (∀ (i : Fin d) (s : Fin n) (x : E), (𝔼 e : Fin d → Bool,
        (if e i then (1 : ℝ) else -1) * F (e, s) x) = a i s * f i x) ∧
      Real.sqrt (𝔼 p, ‖F p‖ ^ 2) ≤ C * Real.sqrt (∑ i, ‖f i‖ ^ 2) := by
  classical
  have hlift (s : Fin n) := finite_dual_rademacher_lifting hC hcotype (fun i => a i s • f i)
  choose g hg hcost using hlift
  refine ⟨fun p => g p.2 p.1, ?_, ?_⟩
  · intro i s x
    simpa only [smul_apply, smul_eq_mul] using hg s i x
  · have hcost_sq (s : Fin n) :
        (𝔼 e, ‖g s e‖ ^ 2) ≤ C ^ 2 * ∑ i, a i s ^ 2 * ‖f i‖ ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hcost s) 2
      rw [Real.sq_sqrt (by positivity), mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
      rw [Fintype.expect_eq_sum_div_card]
      simpa only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using h
    have havg : (𝔼 p : (Fin d → Bool) × Fin n, ‖g p.2 p.1‖ ^ 2) ≤
        C ^ 2 * ∑ i, ‖f i‖ ^ 2 := by
      rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
      calc
        _ ≤ 𝔼 s : Fin n, C ^ 2 * (∑ i, a i s ^ 2 * ‖f i‖ ^ 2) :=
          Finset.expect_le_expect fun s _ => hcost_sq s
        _ = _ := by
          simp_rw [← Finset.mul_expect, Finset.expect_sum_comm, ← Finset.expect_mul, ha, one_mul]
    calc
      _ ≤ Real.sqrt (C ^ 2 * ∑ i, ‖f i‖ ^ 2) := Real.sqrt_le_sqrt havg
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]

end ScalarPlusNuclear.Proofs
