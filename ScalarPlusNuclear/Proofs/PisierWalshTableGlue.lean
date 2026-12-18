import ScalarPlusNuclear.Proofs.PisierWalshStep

noncomputable section

open scoped BigOperators

namespace ScalarPlusNuclear.Proofs

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def coordinate {d : ℕ} (i : Fin d) (e : Fin d → Bool) : ℝ :=
  if e i then 1 else -1

private theorem walsh_singleton {d : ℕ} (i : Fin d) (e : Fin d → Bool) :
    walshCharacter {i} e = coordinate i e := by
  rw [walshCharacter, Finset.prod_singleton]
  rfl

private theorem walsh_sum_singletons {d : ℕ} (f : Finset (Fin d) → ℝ) :
    (∑ A : Finset (Fin d), if A.card = 1 then f A else 0) = ∑ i : Fin d, f {i} := by
  classical
  rw [← Finset.sum_filter, ← Finset.powerset_univ]
  have h : ((Finset.univ : Finset (Fin d)).powerset.filter fun A => A.card = 1) =
      (Finset.univ : Finset (Fin d)).powersetCard 1 := by
    ext A
    simp [Finset.mem_powersetCard]
  rw [h, Finset.powersetCard_one, Finset.sum_map]
  rfl

private theorem radius_coefficient_eval {d n : ℕ} {Z : Type} [AddCommGroup Z] [Module ℝ Z]
    (L : Z →ₗ[ℝ] ℝ) (a : Fin d → Fin n → ℝ) (G : (Fin d → Bool) × Fin n → Z)
    (i : Fin d) :
    L ((Fintype.card ((Fin d → Bool) × Fin n) : ℝ)⁻¹ •
      ∑ p, (a i p.2 * coordinate i p.1) • G p) =
    (𝔼 s : Fin n, a i s * walshCoefficient (fun e => L (G (e,s))) {i}) := by
  calc
    _ = 𝔼 p : (Fin d → Bool) × Fin n, (a i p.2 * coordinate i p.1) * L (G p) := by
      simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, map_sum, map_smul, smul_eq_mul]
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
      refine Finset.expect_congr rfl fun s _ => ?_
      rw [walshCoefficient, Finset.mul_expect]
      refine Finset.expect_congr rfl fun e _ => ?_
      rw [walsh_singleton]
      ring

private theorem scaled_radius_norm {d n : ℕ} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hn : 0 < n) (u : (Fin d → Bool) × Fin n → Z) :
    Real.sqrt (∑ p : Fin n × (Fin d → Bool), ‖Real.sqrt ((n : ℝ)⁻¹) • u (p.2,p.1)‖ ^ 2) /
        Real.sqrt (Fintype.card (Fin d → Bool) : ℝ) =
      Real.sqrt ((∑ p, ‖u p‖ ^ 2) / (Fintype.card ((Fin d → Bool) × Fin n) : ℝ)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsign : 0 < (Fintype.card (Fin d → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs : ∑ p : Fin n × (Fin d → Bool), ‖u (p.2,p.1)‖ ^ 2 = ∑ p, ‖u p‖ ^ 2 := by
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_comm
  simp only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← Finset.mul_sum,
    Real.sq_sqrt (inv_nonneg.mpr hn'.le), hs]
  rw [← Real.sqrt_div (mul_nonneg (inv_nonneg.mpr hn'.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  congr 1
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  field_simp

set_option maxHeartbeats 1000000 in
/-- Finite radius/sign lifts with compatible coefficients supply the exact
singleton pairing and the normalized cost required by the Walsh step. -/
theorem pisierWalshTables_of_radius_coefficients {d n : ℕ} (hn : 0 < n)
    (f : Fin d → Dual ℝ E) (y : Fin d → Y) (a : Fin d → Fin n → ℝ)
    (F : (Fin d → Bool) × Fin n → Dual ℝ E) (G : (Fin d → Bool) × Fin n → Y)
    (hF : ∀ (i : Fin d) (s : Fin n) (x : E),
      (𝔼 e : Fin d → Bool, (if e i then (1 : ℝ) else -1) * F (e,s) x) = a i s * f i x)
    (hG : ∀ i : Fin d, (Fintype.card ((Fin d → Bool) × Fin n) : ℝ)⁻¹ •
      (∑ p, (a i p.2 * (if p.1 i then (1 : ℝ) else -1)) • G p) = y i)
    {B : ℝ} (hcost :
      Real.sqrt ((∑ p, ‖F p‖ ^ 2) / (Fintype.card ((Fin d → Bool) × Fin n) : ℝ)) *
      Real.sqrt ((∑ p, ‖G p‖ ^ 2) / (Fintype.card ((Fin d → Bool) × Fin n) : ℝ)) ≤ B) :
    Nonempty (PisierWalshTables (∑ i, (f i).smulRight (y i)) B) := by
  classical
  let r : ℝ := (n : ℝ)⁻¹
  let t := Real.sqrt r
  have ht : t ^ 2 = r := Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _))
  let F' : Fin n × (Fin d → Bool) → Dual ℝ E := fun p => t • F (p.2,p.1)
  let G' : Fin n × (Fin d → Bool) → Y := fun p => t • G (p.2,p.1)
  refine ⟨⟨n,d,F',G',?_,?_⟩⟩
  · have hcard : 0 ≤ (Fintype.card (Fin d → Bool) : ℝ) := Nat.cast_nonneg _
    calc
      _ = (Real.sqrt (∑ p, ‖F' p‖ ^ 2) / Real.sqrt (Fintype.card (Fin d → Bool) : ℝ)) *
          (Real.sqrt (∑ p, ‖G' p‖ ^ 2) / Real.sqrt (Fintype.card (Fin d → Bool) : ℝ)) := by
        rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt hcard, div_eq_inv_mul, mul_assoc]
      _ ≤ _ := by
        simp only [F', G', t, r, scaled_radius_norm hn F, scaled_radius_norm hn G]
        exact hcost
  · intro x g
    have hFpair (s : Fin n) (i : Fin d) :
        walshCoefficient (fun e => F' (s,e) x) {i} = t * (a i s * f i x) := by
      have hbase : walshCoefficient (fun e => F (e,s) x) {i} = a i s * f i x := by
        simpa only [walshCoefficient, walsh_singleton, coordinate, mul_comm] using hF i s x
      simp only [F', smul_apply, smul_eq_mul, walshCoefficient, mul_assoc, ← Finset.mul_expect]
      change t * walshCoefficient (fun e => F (e,s) x) {i} = _
      rw [hbase]
    have hGscale (s : Fin n) (i : Fin d) :
        walshCoefficient (fun e => g (G' (s,e))) {i} =
          t * walshCoefficient (fun e => g (G (e,s))) {i} := by
      simp only [G', map_smul, smul_eq_mul, walshCoefficient, mul_assoc, ← Finset.mul_expect]
    have hGpair (i : Fin d) :
        g (y i) = r * ∑ s, a i s * walshCoefficient (fun e => g (G (e,s))) {i} := by
      have h := radius_coefficient_eval g.toLinearMap a G i
      rw [show (Fintype.card ((Fin d → Bool) × Fin n) : ℝ)⁻¹ •
        (∑ p, (a i p.2 * coordinate i p.1) • G p) = y i from hG i] at h
      simpa only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_eq_inv_mul, r,
        ContinuousLinearMap.coe_coe] using h
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, map_sum, map_smul,
      smul_eq_mul, walsh_sum_singletons, hFpair, hGscale]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hGpair, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show r = t ^ 2 from ht.symm]
    ring

end ScalarPlusNuclear.Proofs
