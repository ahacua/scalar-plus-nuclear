import ScalarPlusNuclear.Proofs.PisierGaussianTesting
import ScalarPlusNuclear.Proofs.GaussianGridNorm
import ScalarPlusNuclear.Proofs.GaussianSignRadius
import ScalarPlusNuclear.Proofs.PisierRadiusSource
import ScalarPlusNuclear.Proofs.PisierWalshTableGlue

noncomputable section

open scoped BigOperators

namespace ScalarPlusNuclear.Proofs

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem zero_walsh_tables {B : ℝ} (hB : 0 ≤ B) :
    Nonempty (PisierWalshTables (0 : E →L[ℝ] Y) B) := by
  refine ⟨⟨0, 0, 0, 0, ?_, ?_⟩⟩
  · simpa using hB
  · simp

private theorem radius_orthonormal {d n : ℕ} (a : Fin d → Fin n → ℝ)
    (ha : ∀ i : Fin d, (𝔼 s, a i s ^ 2) = 1) (i j : Fin d) :
    (𝔼 p : (Fin d → Bool) × Fin n,
      (a i p.2 * (if p.1 i then (1 : ℝ) else -1)) * (a j p.2 * (if p.1 j then 1 else -1))) =
        if i = j then 1 else 0 := by
  calc
    _ = (𝔼 p : (Fin d → Bool) × Fin n,
        ((if p.1 i then (1 : ℝ) else -1) * (if p.1 j then 1 else -1)) * (a i p.2 * a j p.2)) := by
      congr 1
      funext p
      ring
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      rw [← Fintype.expect_mul_expect
        (fun e : Fin d → Bool => (if e i then (1 : ℝ) else -1) * (if e j then 1 else -1))
        (fun s : Fin n => a i s * a j s), expect_coordinateSign_mul]
      by_cases h : i = j
      · subst j
        simpa only [ite_true, one_mul, ← pow_two] using ha i
      · simp [h]

private theorem finite_walsh_for_factorization {CE CG : ℝ}
    (hCE : 0 < CE) (hCG : 0 < CG)
    (hE : ∀ (d : ℕ) (x : Fin d → E), Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ CE * rademacherMean x)
    (hY : ∀ (d : ℕ) (x : Fin d → Dual ℝ Y), Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ CG * gaussianMean x)
    (p : FiniteHilbertFactorization E Y) :
    Nonempty (PisierWalshTables p.operator ((10 * CE * CG) * p.cost)) := by
  classical
  let B := p.firstBound
  let D := p.secondBound
  have hconst : 0 ≤ 10 * CE * CG := by positivity
  have hp0 : 0 ≤ (10 * CE * CG) * p.cost := mul_nonneg hconst p.cost_nonneg
  by_cases hp : p.cost = 0
  · rw [norm_le_zero_iff.mp (p.norm_operator_le_cost.trans_eq hp)]
    exact zero_walsh_tables hp0
  have hB : 0 < B := by
    refine lt_of_le_of_ne p.firstSumming.1 fun he => hp ?_
    change B * D = 0
    rw [← he, zero_mul]
  have hD : 0 < D := by
    refine lt_of_le_of_ne p.secondAdjointSumming.1 fun he => hp ?_
    change B * D = 0
    rw [← he, mul_zero]
  let _ := p.finite
  obtain ⟨d, f, R, hR, hRn, hf⟩ := exists_exact_finite_coefficients p.first hB p.firstSumming
  let V := p.second.comp R
  let y (i : Fin d) := V (unitVec ℝ i)
  have hrepr : p.operator = ∑ i, (f i).smulRight (y i) := by
    ext x
    change p.second (p.first x) = _
    rw [hR, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [← euclidean_sum_unitVec (finiteRowsAnalysis f x)]
    simp only [map_sum, map_smul, finiteRowsAnalysis_eval, sum_apply, ContinuousLinearMap.smulRight_apply,
      y, V, ContinuousLinearMap.comp_apply]
  by_cases hd : d = 0
  · subst d
    rw [hrepr, Finset.univ_eq_empty, Finset.sum_empty]
    exact zero_walsh_tables hp0
  let _ : NeZero d := ⟨hd⟩
  have hV : PiTwoBound (realAdjoint V) D := by
    change PiTwoBound (realAdjoint (p.second.comp R)) D
    rw [realAdjoint_comp_map]
    exact piTwoBound_comp_contraction _ ((realAdjoint_norm_le R).trans hRn) p.secondAdjointSumming
  obtain ⟨n, r, hn, hr, hgrid⟩ := exists_gaussian_sign_rows d 0 (by positivity : 0 < (2 * CG)⁻¹)
  let _ : NeZero n := ⟨hn.ne'⟩
  let Ω := (Fin d → Bool) × Fin n
  let a (i : Fin d) (s : Fin n) := r s i
  let φ (i : Fin d) (z : Ω) := a i z.2 * (if z.1 i then (1 : ℝ) else -1)
  let grid (z : Ω) := gaussianRowSign z.1 (r z.2)
  have hφ : ∀ i j, (𝔼 z, φ i z * φ j z) = if i = j then 1 else 0 := radius_orthonormal a hr
  have hφgrid (i : Fin d) (z : Ω) : φ i z = grid z i := by
    rw [show grid z i = _ from gaussianRowSign_apply z.1 (r z.2) i]
    exact mul_comm _ _
  have htest (x : Fin d → Dual ℝ Y) : |∑ i, x i (y i)| ≤
      (4 * D * CG) * Real.sqrt ((∑ z : Ω, ‖∑ i, φ i z • x i‖ ^ 2) / (Fintype.card Ω : ℝ)) := by
    have h := gaussian_range_testing V hD hV hCG hY x
    have hg := gaussianMean_le_two_gridL2 x hCG (hY d x) grid hgrid
    calc
      _ ≤ (2 * D * CG) * gaussianMean x := h
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by simp only [gaussianColumnMap_apply, ← hφgrid]; ring
  obtain ⟨G, hG, hGcost⟩ := finite_orthonormal_lifting_of_dual_testing φ hφ y
    (by positivity : 0 ≤ 4 * D * CG) htest (by positivity : 0 < D * CG)
  obtain ⟨F, hF, hFcost⟩ := finite_radius_source_lifting hCE.le hE f a hr
  have hf' : Real.sqrt (∑ i, ‖f i‖ ^ 2) ≤ 2 * B :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hf.trans_eq (by ring)⟩
  have hF' : Real.sqrt ((∑ z, ‖F z‖ ^ 2) / (Fintype.card Ω : ℝ)) ≤ 2 * CE * B := by
    rw [← Fintype.expect_eq_sum_div_card]
    exact hFcost.trans ((mul_le_mul_of_nonneg_left hf' hCE.le).trans_eq (by ring))
  have hG' : Real.sqrt ((∑ z, ‖G z‖ ^ 2) / (Fintype.card Ω : ℝ)) ≤ 5 * D * CG :=
    hGcost.trans_eq (by ring)
  have hcost := (mul_le_mul hF' hG' (Real.sqrt_nonneg _) (by positivity : 0 ≤ 2 * CE * B)).trans_eq
    (show (2 * CE * B) * (5 * D * CG) = (10 * CE * CG) * p.cost by
      change (2 * CE * B) * (5 * D * CG) = (10 * CE * CG) * (B * D)
      ring)
  rw [hrepr]
  exact pisierWalshTables_of_radius_coefficients hn f y a F G hF hG hcost

theorem finitePisierWalshTableExistence : FinitePisierWalshTableExistence := by
  intro E Y _ _ _ _ _ _ hE hY
  obtain ⟨CE, hCE, hE⟩ := hE
  obtain ⟨CG, hCG, hY⟩ := gaussianCotype_of_rademacher hY
  refine ⟨10 * CE * CG, by positivity, finite_walsh_for_factorization hCE hCG ?_ hY⟩
  intro d x
  rw [rademacherMean_eq_sign_average]
  exact hE d x

theorem proposition73 : ScalarPlusNuclear.Proposition73 :=
  proposition73_of_walshTables finitePisierWalshTableExistence

end ScalarPlusNuclear.Proofs
