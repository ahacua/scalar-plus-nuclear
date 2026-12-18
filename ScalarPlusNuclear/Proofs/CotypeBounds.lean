import ScalarPlusNuclear.Proofs.CotypeConstruction

noncomputable section

open Filter Topology Metric MeasureTheory ProbabilityTheory

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ACRun}

private def gaussianOperatorMean {d : ℕ} (A : Hilb ℝ d →L[ℝ] X) : ℝ :=
  ∫ g : Hilb ℝ d, ‖A g‖ ∂stdGaussian (Hilb ℝ d)

private theorem gaussianOperatorMean_compare {d : ℕ} (A B : Hilb ℝ d →L[ℝ] X) :
    gaussianOperatorMean A ≤ gaussianOperatorMean B +
      ‖A - B‖ * ∫ g : Hilb ℝ d, ‖g‖ ∂stdGaussian (Hilb ℝ d) := by
  let μ := stdGaussian (Hilb ℝ d)
  have hident : Integrable (id : Hilb ℝ d → Hilb ℝ d) μ := IsGaussian.integrable_id
  have hB : Integrable (fun g => ‖B g‖) μ := (B.integrable_comp hident).norm
  have hA : Integrable (fun g => ‖A g‖) μ := (A.integrable_comp hident).norm
  have hnorm : Integrable (fun g : Hilb ℝ d => ‖g‖) μ := hident.norm
  calc
    _ ≤ ∫ g, ‖B g‖ + ‖A - B‖ * ‖g‖ ∂μ := by
      apply integral_mono hA (hB.add (hnorm.const_mul _))
      intro g
      have h := (A - B).le_opNorm g
      change ‖A g - B g‖ ≤ _ at h
      calc
        ‖A g‖ = ‖B g + (A g - B g)‖ := by rw [add_comm, sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl h)
    _ = _ := by
      rw [integral_add hB (hnorm.const_mul _), integral_const_mul]
      rfl

private theorem continuous_gaussianOperatorMean {d : ℕ} :
    Continuous (gaussianOperatorMean (X := X) (d := d)) := by
  let C := ∫ g : Hilb ℝ d, ‖g‖ ∂stdGaussian (Hilb ℝ d)
  have hC : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  let C₀ : NNReal := ⟨C,hC⟩
  apply LipschitzWith.continuous (K := C₀)
  rw [lipschitzWith_iff_dist_le_mul]
  intro A B
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  have h₁ : gaussianOperatorMean A ≤ gaussianOperatorMean B + ‖A - B‖ * C :=
    gaussianOperatorMean_compare A B
  have h₂ : gaussianOperatorMean B ≤ gaussianOperatorMean A + ‖B - A‖ * C :=
    gaussianOperatorMean_compare B A
  rw [norm_sub_rev B A] at h₂
  change -(C * ‖A - B‖) ≤ gaussianOperatorMean A - gaussianOperatorMean B ∧
    gaussianOperatorMean A - gaussianOperatorMean B ≤ C * ‖A - B‖
  constructor <;> nlinarith

theorem continuous_gaussianMean {d : ℕ} : Continuous (gaussianMean (X := X) (d := d)) := by
  let K : (Fin d → X) →L[ℝ] Hilb ℝ d →L[ℝ] X :=
    ∑ i, (ContinuousLinearMap.smulRightL ℝ (Hilb ℝ d) X (EuclideanSpace.proj i)).comp
      (ContinuousLinearMap.proj i)
  have hK (x : Fin d → X) : K x = gaussianSynthesis x := by
    ext g
    simp only [K, sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.smulRightL_apply_apply, gaussianSynthesis_apply]
    rfl
  have h : gaussianMean (X := X) (d := d) = gaussianOperatorMean ∘ K := by
    funext x
    rw [Function.comp_apply, hK, gaussianMean_eq_synthesis]
    rfl
  rw [h]
  exact continuous_gaussianOperatorMean.comp K.continuous

private theorem dense_finite_stage_tuples (c : Construction r X) (d : ℕ) :
    Dense {x : Fin d → X | ∃ m, 0 < m ∧ ∀ i, x i ∈ c.E m} := by
  classical
  apply (dense_pi (I := Set.univ)
    (s := fun _ : Fin d => {x : X | ∃ n, 0 < n ∧ x ∈ c.E n})
    (fun _ _ => c.dense)).mono
  intro x hx
  have h (i : Fin d) : ∃ m, 0 < m ∧ x i ∈ c.E m := hx i (Set.mem_univ i)
  choose m hm hm' using h
  let N := max 1 (Finset.univ.sup m)
  have hN : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨N,hN,fun i => construction_stage_le c (hm i) ?_ (hm' i)⟩
  exact (Finset.le_sup (f := m) (Finset.mem_univ i)).trans (le_max_right _ _)

theorem gaussian_primal_bound [CompleteSpace X] (c : Construction r X) {d : ℕ} (x : Fin d → X) :
    Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ r.B * gaussianMean x := by
  let S := {x : Fin d → X | ∃ m, 0 < m ∧ ∀ i, x i ∈ c.E m}
  let Q := {x : Fin d → X | Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ r.B * gaussianMean x}
  have hclosed : IsClosed Q := isClosed_le (by fun_prop) (continuous_gaussianMean.const_mul _)
  have hs : S ⊆ Q := by
    rintro y ⟨m,hm,hy⟩
    exact gaussian_primal_bound_in_stage c hm hy
  exact closure_minimal hs hclosed (dense_finite_stage_tuples c d x)

private theorem gaussian_dual_bound_contractions (c : Construction r X) {d : ℕ} (hd : 0 < d)
    (f : Fin d → Dual ℝ X) (D : Hilb ℝ d →L[ℝ] X) (hD : ‖D‖ ≤ 1) :
    c.η * (∑ a, f a (D (unitVec ℝ a))) ≤ gaussianMean f := by
  let S := {D : Hilb ℝ d →L[ℝ] X | ∃ n, 0 < n ∧ IsContractionInto (c.E n) D}
  let Q := {D : Hilb ℝ d →L[ℝ] X | c.η * (∑ a, f a (D (unitVec ℝ a))) ≤ gaussianMean f}
  have hh : Continuous (fun D : Hilb ℝ d →L[ℝ] X => c.η * (∑ a, f a (D (unitVec ℝ a)))) := by
    fun_prop
  have hclosed : IsClosed Q := isClosed_le hh continuous_const
  have hs : S ⊆ Q := by
    rintro V ⟨m,hm,hV⟩
    let n := max m d
    have hn : 0 < n := hm.trans_le (le_max_left _ _)
    have hnL : IsContractionInto (c.E n) V :=
      ⟨hV.1, fun g => construction_stage_le c hm (le_max_left _ _) (hV.2 g)⟩
    have hv : V ∈ closure Q := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨k, L, hL, hD'⟩ := (c.lists n hn).2.2 d V hd (le_max_right _ _) hnL ε hε
      exact ⟨L, gaussian_dual_bound_listed c hn hL f, by simpa only [dist_eq_norm] using hD'⟩
    rwa [hclosed.closure_eq] at hv
  exact closure_minimal hs hclosed (finite_stage_contractions_dense c D hD)

theorem exists_unitBall_apply_approx (f : Dual ℝ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : X, ‖x‖ ≤ 1 ∧ ‖f‖ ≤ f x + ε := by
  by_contra! h
  have h₀ : 0 ≤ ‖f‖ - ε := by
    have H := h 0 (by simp)
    simp only [map_zero, zero_add] at H
    linarith
  have H := ContinuousLinearMap.opNorm_le_of_unit_norm (f := f) h₀ fun x hx => by
    have h₁ := h x hx.le
    have h₂ := h (-x) (by simpa only [norm_neg] using hx.le)
    rw [map_neg] at h₂
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  linarith

theorem gaussian_dual_bound (c : Construction r X) {d : ℕ} (f : Fin d → Dual ℝ X) :
    Real.sqrt (∑ a, ‖f a‖ ^ 2) ≤ c.η⁻¹ * gaussianMean f := by
  let R := Real.sqrt (∑ a, ‖f a‖ ^ 2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hη : 0 < c.η := c.η_pos
  by_cases hRzero : R = 0
  · change R ≤ _
    rw [hRzero]
    exact mul_nonneg (inv_nonneg.mpr hη.le) (gaussianMean_nonneg f)
  have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hRzero)
  have hd : 0 < d := by
    by_contra! hd
    obtain rfl : d = 0 := Nat.eq_zero_of_le_zero hd
    exact hRzero (by simp [R])
  let a (i : Fin d) := ‖f i‖ / R
  have ha i : 0 ≤ a i := div_nonneg (norm_nonneg _) hR
  have hR₂ : R ^ 2 = ∑ a, ‖f a‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have ha₂ : (∑ i, a i ^ 2) = 1 := by
    simp only [a, div_pow, ← Finset.sum_div, ← hR₂, div_self (pow_ne_zero _ hRzero)]
  have ha₁ (i : Fin d) : a i ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) zero_le_one
    rw [one_pow, ← ha₂]
    exact Finset.single_le_sum (f := fun i => a i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hRsum : (∑ i, a i * ‖f i‖) = R := by
    have heq (i : Fin d) : a i * ‖f i‖ = ‖f i‖ ^ 2 / R := by dsimp [a]; ring
    rw [Finset.sum_congr rfl (fun i _ => heq i), ← Finset.sum_div, ← hR₂]
    field_simp
  change R ≤ _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε / (d + 1 : ℝ)
  have hδ : 0 < δ := div_pos hε (by positivity)
  choose y hy hy' using fun i : Fin d => exists_unitBall_apply_approx (f i) hδ
  let x (i : Fin d) := a i • y i
  have hx₀ (i : Fin d) : ‖x i‖ ≤ a i := by
    change ‖a i • y i‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (ha _)]
    exact mul_le_of_le_one_right (ha _) (hy i)
  have hx' : (∑ i, ‖x i‖ ^ 2) ≤ 1 := by
    rw [← ha₂]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hx₀ i) 2
  have hD : ‖gaussianSynthesis x‖ ≤ 1 :=
    (gaussianSynthesis_norm_le x).trans (Real.sqrt_le_iff.mpr ⟨zero_le_one, by rwa [one_pow]⟩)
  have hfinite := gaussian_dual_bound_contractions c hd f (gaussianSynthesis x) hD
  simp only [gaussianSynthesis_unitVec] at hfinite
  have hfinite' : (∑ i, f i (x i)) ≤ c.η⁻¹ * gaussianMean f := by
    rw [← div_eq_inv_mul, le_div_iff₀ hη, mul_comm]
    exact hfinite
  have hδsum : δ * (∑ i, a i) ≤ ε := by
    have h : (∑ i, a i) ≤ d := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha₁ i)
    have heq : δ * (d + 1 : ℝ) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h hδ.le]
  calc
    R = ∑ i, a i * ‖f i‖ := hRsum.symm
    _ ≤ ∑ i, a i * (f i (y i) + δ) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hy' i) (ha i)
    _ = (∑ i, f i (x i)) + δ * (∑ i, a i) := by
      simp only [x, map_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ ≤ _ := add_le_add hfinite' hδsum

end ScalarPlusNuclear.Proofs
