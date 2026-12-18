import ScalarPlusNuclear.Proofs.PisierRows
import ScalarPlusNuclear.Proofs.RieszWalsh

noncomputable section

open scoped BigOperators

namespace ScalarPlusNuclear.Proofs

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def rowNorm {ι X : Type} [Fintype ι] [NormedAddCommGroup X] (z : ι → X) : ℝ :=
  Real.sqrt (∑ i, ‖z i‖ ^ 2)

private theorem rowNorm_nonneg {ι X : Type} [Fintype ι] [NormedAddCommGroup X] (z : ι → X) :
    0 ≤ rowNorm z := Real.sqrt_nonneg _

private theorem rowNorm_smul {ι X : Type} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : ℝ) (z : ι → X) : rowNorm (fun i => r • z i) = |r| * rowNorm z := by
  simp only [rowNorm, norm_smul, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),
    Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]

private theorem rowNorm_convolution {n d : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k : (Fin d → Bool) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hk : (𝔼 b : Fin d → Bool, |k b|) ≤ M) (f : Fin n × (Fin d → Bool) → X) :
    rowNorm (fun (s,b) => walshConvolution k (fun e => f (s,e)) b) ≤ M * rowNorm f := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hM (rowNorm_nonneg f))
  let z := fun (s,b) => walshConvolution k (fun e => f (s,e)) b
  change rowNorm z ^ 2 ≤ (M * rowNorm f) ^ 2
  have hs (g : Fin n × (Fin d → Bool) → X) : rowNorm g ^ 2 = ∑ p, ‖g p‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [mul_pow, hs z, hs f]
  simp only [Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  let a := WithLp.toLp 2 (walshConvolution k (fun e => f (s,e)))
  let b := WithLp.toLp 2 (fun e : Fin d → Bool => f (s,e))
  have hab : ‖a‖ ≤ M * ‖b‖ := (walshConvolution_norm_le k _).trans
    (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hab 2
  change (∑ e, ‖a e‖ ^ 2) ≤ M ^ 2 * ∑ e, ‖b e‖ ^ 2
  rwa [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hsq

private def cubeWeight (d : ℕ) : ℝ := (Fintype.card (Fin d → Bool) : ℝ)⁻¹

private theorem cubeWeight_pos (d : ℕ) : 0 < cubeWeight d :=
  inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

private def tableOperator {n d : ℕ} (f : Fin n × (Fin d → Bool) → Dual ℝ E)
    (y : Fin n × (Fin d → Bool) → Y) : E →L[ℝ] Y :=
  ∑ p, (cubeWeight d • f p).smulRight (y p)

private theorem tableOperator_pair {n d : ℕ} (f : Fin n × (Fin d → Bool) → Dual ℝ E)
    (y : Fin n × (Fin d → Bool) → Y) (x : E) (g : Dual ℝ Y) :
    g (tableOperator f y x) = ∑ s : Fin n, 𝔼 b : Fin d → Bool, f (s,b) x * g (y (s,b)) := by
  simp only [tableOperator, sum_apply, ContinuousLinearMap.smulRight_apply, map_sum, map_smul,
    smul_apply, smul_eq_mul, Fintype.sum_prod_type,
    Fintype.expect_eq_sum_div_card, div_eq_inv_mul, ← Finset.mul_sum, mul_assoc, cubeWeight]

/-- Output required from the coefficient, rotation, and lifting step. The
auxiliary finite index encodes the discretized distribution of the radii,
with probability weights absorbed into the two tables. -/
structure PisierWalshTables (T : E →L[ℝ] Y) (B : ℝ) where
  n : ℕ
  d : ℕ
  first : Fin n × (Fin d → Bool) → Dual ℝ E
  second : Fin n × (Fin d → Bool) → Y
  cost : (Fintype.card (Fin d → Bool) : ℝ)⁻¹ * Real.sqrt (∑ p, ‖first p‖ ^ 2) *
    Real.sqrt (∑ p, ‖second p‖ ^ 2) ≤ B
  pairing : ∀ x : E, ∀ g : Dual ℝ Y, g (T x) = ∑ s : Fin n,
    ∑ A : Finset (Fin d), if A.card = 1 then
      walshCoefficient (fun b => first (s,b) x) A *
        walshCoefficient (fun b => g (second (s,b))) A else 0

private theorem walshHigher_residual_sum {d : ℕ} {ε : ℝ} (hp : 0 < ε) (hε : ε ≤ 1)
    (f : (Fin d → Bool) → ℝ) :
    (∑ b : Fin d → Bool, walshConvolution (rieszWalshKernel ε) (walshHigher f) b ^ 2) ≤
      ε ^ 2 * ∑ b : Fin d → Bool, f b ^ 2 := by
  have hz := rieszWalsh_convolution_residual_l2 hp hε (walshHigher f) (fun i => by
    simp [walshHigher_coefficient])
  have hh := walshHigher_norm_l2 f
  have H := hz.trans (mul_le_mul_of_nonneg_left hh (sq_nonneg ε))
  have hN : 0 < (Fintype.card (Fin d → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [Fintype.expect_eq_sum_div_card, ← mul_div_assoc] at H
  exact (div_le_div_iff_of_pos_right hN).mp H

private theorem walshHigher_sum {d : ℕ} (f : (Fin d → Bool) → ℝ) :
    (∑ b : Fin d → Bool, walshHigher f b ^ 2) ≤ ∑ b : Fin d → Bool, f b ^ 2 := by
  have hN : 0 < (Fintype.card (Fin d → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have H := walshHigher_norm_l2 f
  simp only [Fintype.expect_eq_sum_div_card] at H
  exact (div_le_div_iff_of_pos_right hN).mp H

/-- The finite table premise supplies the nuclear main term and a factorized
residual whose cost is reduced by the Riesz multiplier. -/
theorem PisierWalshTables.decompose {T : E →L[ℝ] Y} {B ε : ℝ}
    (W : PisierWalshTables T B) (hp : 0 < ε) (hε : ε ≤ 1) :
    ∃ (N : E →L[ℝ] Y) (q : FiniteHilbertFactorization E Y),
      T = N + q.operator ∧ NuclearBound N ((2 / ε) * B) ∧ q.cost ≤ ε * B := by
  classical
  let k : (Fin W.d → Bool) → ℝ := rieszWalshKernel ε
  let F := W.first
  let G := W.second
  let Fc := fun (s,b) => walshConvolution k (fun e => F (s,e)) b
  let Fr := fun (s,b) => walshConvolution k (walshHigherVector (fun e => F (s,e))) b
  let Gr := fun (s,b) => walshHigherVector (fun e => G (s,e)) b
  let r := cubeWeight W.d
  let u := fun p => -r • Fr p
  let f := fun p => (ε * r) • F p
  let N := tableOperator Fc G
  have hleft (x : E) : (∑ p, u p x ^ 2) ≤ ∑ p, f p x ^ 2 := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun s _ => ?_
    let L : Dual ℝ E →ₗ[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ x).toLinearMap
    have hs := walshHigher_residual_sum hp hε (fun e => F (s,e) x)
    have he (b : Fin W.d → Bool) : Fr (s,b) x =
        walshConvolution k (walshHigher (fun e => F (s,e) x)) b := by
      change L (walshConvolution k (walshHigherVector (fun e => F (s,e))) b) = _
      simp only [map_walshConvolution, eval_walshHigherVector, L,
        ContinuousLinearMap.coe_coe, ContinuousLinearMap.apply_apply]
    simp only [u, f, smul_apply, smul_eq_mul, mul_pow, neg_sq, he, ← Finset.mul_sum]
    rw [mul_comm (ε ^ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (sq_nonneg r)
  have hright (g : Dual ℝ Y) : (∑ p, g (Gr p) ^ 2) ≤ ∑ p, g (G p) ^ 2 := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun s _ => ?_
    have he (b : Fin W.d → Bool) : g (Gr (s,b)) = walshHigher (fun e => g (G (s,e))) b :=
      eval_walshHigherVector g.toLinearMap _ _
    simpa only [he] using walshHigher_sum (fun e => g (G (s,e)))
  let q := finiteRowsFactorization u f Gr G hleft hright
  have hq : q.operator = -tableOperator Fr Gr := by
    rw [finiteRowsFactorization_operator u f Gr G hleft hright]
    ext x
    simp only [tableOperator, u, r, neg_smul, neg_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, neg_smul,
      Finset.sum_neg_distrib]
  refine ⟨N, q, ?_, ?_, ?_⟩
  · ext x
    have H (g : Dual ℝ Y) : g (T x) = g ((N + q.operator) x) := by
      rw [add_apply, map_add, hq, neg_apply, map_neg]
      change g (T x) = g (tableOperator Fc G x) + -g (tableOperator Fr Gr x)
      rw [W.pairing, tableOperator_pair, tableOperator_pair, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      let L : Dual ℝ E →ₗ[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ x).toLinearMap
      have hc (b : Fin W.d → Bool) : Fc (s,b) x = walshConvolution k (fun e => F (s,e) x) b :=
        map_walshConvolution L k (fun e => F (s,e)) b
      have hr (b : Fin W.d → Bool) : Fr (s,b) x =
          walshConvolution k (walshHigher (fun e => F (s,e) x)) b := by
        change L (walshConvolution k (walshHigherVector (fun e => F (s,e))) b) = _
        simp only [map_walshConvolution, eval_walshHigherVector, L,
          ContinuousLinearMap.coe_coe, ContinuousLinearMap.apply_apply]
      have hg (b : Fin W.d → Bool) : g (Gr (s,b)) = walshHigher (fun e => g (G (s,e))) b :=
        eval_walshHigherVector g.toLinearMap _ _
      simp only [hc, hr, hg, k]
      rw [rieszWalsh_pairing_split hp.ne']
      abel
    obtain ⟨g, _, hg⟩ := exists_dual_vector'' ℝ (T x - (N + q.operator) x)
    rw [map_sub, H g, sub_self] at hg
    exact sub_eq_zero.mp (norm_eq_zero.mp hg.symm)
  · have hn := nuclearBound_of_finite_rows (fun p => r • Fc p) G
    have hb : rowNorm Fc ≤ (2 / ε) * rowNorm F := rowNorm_convolution (k := k) (M := 2 / ε)
      (div_nonneg (by norm_num) hp.le) (rieszWalshKernel_L1_bound hp hε) F
    apply nuclearBound_mono hn
    change rowNorm (fun p => r • Fc p) * rowNorm G ≤ _
    rw [rowNorm_smul, abs_of_pos (cubeWeight_pos W.d)]
    calc
      _ ≤ r * ((2 / ε) * rowNorm F) * rowNorm G :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (cubeWeight_pos W.d).le) (rowNorm_nonneg G)
      _ = (2 / ε) * (r * rowNorm F * rowNorm G) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left W.cost (div_nonneg (by norm_num) hp.le)
  · change rowNorm f * rowNorm G ≤ _
    rw [rowNorm_smul, abs_of_pos (mul_pos hp (cubeWeight_pos W.d))]
    calc
      _ = ε * (r * rowNorm F * rowNorm G) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left W.cost hp.le

/-- The uniform finite coefficient, Gaussian rotation, and lifting assertion
needed to supply the Walsh tables. The constant is independent of the
intermediate Hilbert dimension and of both summing factors. -/
def FinitePisierWalshTableExistence : Prop :=
  ∀ (E Y : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
    HasCotypeTwo ℝ E → HasCotypeTwo ℝ (Dual ℝ Y) →
    ∃ C : ℝ, 0 < C ∧ ∀ p : FiniteHilbertFactorization E Y,
      Nonempty (PisierWalshTables p.operator (C * p.cost))

/-- Given the uniform coefficient tables, Walsh convolution gives a
half-cost Pisier decomposition. -/
theorem finitePisierDecomposition_of_walshTables (h : FinitePisierWalshTableExistence) :
    FinitePisierDecomposition := by
  intro E Y _ _ _ _ _ _ hE hY
  obtain ⟨C,hC,h⟩ := h E Y hE hY
  let ε := (2 * (1 + C))⁻¹
  have hp : 0 < ε := inv_pos.mpr (by positivity)
  have hε : ε ≤ 1 := (inv_le_one₀ (by positivity : 0 < 2 * (1 + C))).mpr (by linarith)
  have hs : ε * C ≤ 1 / 2 := by
    change (2 * (1 + C))⁻¹ * C ≤ _
    rw [← div_eq_inv_mul, div_le_iff₀ (by positivity : 0 < 2 * (1 + C))]
    linarith
  refine ⟨(2 / ε) * C, mul_pos (div_pos (by norm_num) hp) hC, fun p => ?_⟩
  obtain ⟨W⟩ := h p
  obtain ⟨N,q,hq,hN,hqcost⟩ := W.decompose hp hε
  refine ⟨N,q,hq,?_,hqcost.trans ?_⟩
  · simpa only [mul_assoc] using hN
  · calc
      _ = (ε * C) * p.cost := by ring
      _ ≤ (1 / 2) * p.cost := mul_le_mul_of_nonneg_right hs p.cost_nonneg
      _ = _ := by ring

theorem proposition73_of_walshTables (h : FinitePisierWalshTableExistence) : Proposition73 :=
  proposition73_of_finite_pisier_decomposition (finitePisierDecomposition_of_walshTables h)

end ScalarPlusNuclear.Proofs
