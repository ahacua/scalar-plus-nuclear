import ScalarPlusNuclear.Basic
import ScalarPlusNuclear.Proofs.HilbertTrace
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Normed.Operator.Mul

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X Y : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

abbrev ScalarL2 (𝕜 : Type) [RCLike 𝕜] (ι : Type) := lp (fun _ : ι => 𝕜) 2

private theorem summable_sq_eval {ι : Type} (f : ι → Dual 𝕜 X)
    (hf : Summable fun i => ‖f i‖ ^ 2) (x : X) :
    Summable fun i => ‖f i x‖ ^ 2 :=
  (hf.mul_right (‖x‖ ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun i => by
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 ((f i).le_opNorm x)

private def l2AnalysisLinear {ι : Type} (f : ι → Dual 𝕜 X)
    (hf : Summable fun i => ‖f i‖ ^ 2) : X →ₗ[𝕜] ScalarL2 𝕜 ι where
  toFun x := ⟨fun i => f i x, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using summable_sq_eval f hf x)⟩
  map_add' x y := lp.ext (funext fun i => (f i).map_add x y)
  map_smul' c x := lp.ext (funext fun i => (f i).map_smul c x)

private def l2Analysis {ι : Type} (f : ι → Dual 𝕜 X)
    (hf : Summable fun i => ‖f i‖ ^ 2) : X →L[𝕜] ScalarL2 𝕜 ι :=
  (l2AnalysisLinear f hf).mkContinuous (Real.sqrt (∑' i, ‖f i‖ ^ 2)) fun x => by
    apply lp.norm_le_of_tsum_le (by norm_num) (by positivity)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    change (∑' i, ‖f i x‖ ^ 2) ≤ (Real.sqrt (∑' i, ‖f i‖ ^ 2) * ‖x‖) ^ 2
    rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _), ← hf.tsum_mul_right]
    refine (summable_sq_eval f hf x).tsum_le_tsum ?_ (hf.mul_right _)
    intro i
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 ((f i).le_opNorm x)

private theorem l2Analysis_apply {ι : Type} (f : ι → Dual 𝕜 X)
    (hf : Summable fun i => ‖f i‖ ^ 2) (x : X) (i : ι) : l2Analysis f hf x i = f i x := rfl

private theorem sq_l2Analysis (ι : Type) (f : ScalarL2 𝕜 ι) :
    HasSum (fun i => ‖f i‖ ^ 2) (‖f‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.hasSum_norm (by norm_num) f

private theorem l2Analysis_hilbertSchmidt {ι κ : Type} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (b : HilbertBasis κ 𝕜 H)
    (f : ι → Dual 𝕜 X) (hf : Summable fun i => ‖f i‖ ^ 2) (D : H →L[𝕜] X) :
    Summable fun j => ‖l2Analysis f hf (D (b j))‖ ^ 2 := by
  have hs : Summable (fun p : ι × κ => ‖f p.1 (D (b p.2))‖ ^ 2) := by
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).2
    refine ⟨fun i => (hasSum_sq_apply_hilbertBasis b ((f i).comp D)).summable, ?_⟩
    simp only [show ∀ i, (∑' j, ‖f i (D (b j))‖ ^ 2) = ‖(f i).comp D‖ ^ 2 from
      fun i => (hasSum_sq_apply_hilbertBasis b ((f i).comp D)).tsum_eq]
    apply (hf.mul_right (‖D‖ ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _)
    intro i
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (ContinuousLinearMap.opNorm_comp_le _ _)
  exact (hs.prod_symm.hasSum.prod_fiberwise fun j => sq_l2Analysis ι (l2Analysis f hf (D (b j)))).summable

private def l2Synthesis [CompleteSpace Y] {ι : Type} (y : ι → Y)
    (hy : Summable fun i => ‖y i‖ ^ 2) : ScalarL2 𝕜 ι →L[𝕜] Y :=
  lp.dualPairing 2 2 (fun _ => ContinuousLinearMap.lsmul 𝕜 𝕜)
    (K := 1) (fun _ => by simpa using ContinuousLinearMap.opNorm_lsmul_le (𝕜 := 𝕜) (R := 𝕜) (E := Y))
    |>.flip ⟨y, memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hy)⟩

private theorem l2Synthesis_apply [CompleteSpace Y] {ι : Type} (y : ι → Y)
    (hy : Summable fun i => ‖y i‖ ^ 2) (v : ScalarL2 𝕜 ι) :
    l2Synthesis (𝕜 := 𝕜) y hy v = ∑' i, v i • y i := rfl

private theorem balance_rankOne (f : Dual 𝕜 X) (y : Y) :
    ∃ g : Dual 𝕜 X, ∃ z : Y, g.smulRight z = f.smulRight y ∧
      ‖g‖ ^ 2 = ‖f‖ * ‖y‖ ∧ ‖z‖ ^ 2 = ‖f‖ * ‖y‖ := by
  by_cases hf : f = 0
  · subst f
    exact ⟨0, 0, by simp⟩
  by_cases hy : y = 0
  · subst y
    exact ⟨0, 0, by simp⟩
  let w := Real.sqrt (‖f‖ * ‖y‖)
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hw' : w ^ 2 = ‖f‖ * ‖y‖ := Real.sq_sqrt (by positivity)
  have ha : ‖f‖ ≠ 0 := norm_ne_zero_iff.mpr hf
  have hb : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hab : (w / ‖f‖) * (w / ‖y‖) = 1 := by
    rw [div_mul_div_comm, ← sq, hw', div_self (mul_ne_zero ha hb)]
  refine ⟨(RCLike.ofReal (w / ‖f‖) : 𝕜) • f, (RCLike.ofReal (w / ‖y‖) : 𝕜) • y, ?_, ?_, ?_⟩
  · ext x
    change ((RCLike.ofReal (w / ‖f‖) : 𝕜) * f x) •
      ((RCLike.ofReal (w / ‖y‖) : 𝕜) • y) = f x • y
    rw [smul_smul, mul_right_comm, ← RCLike.ofReal_mul, hab, RCLike.ofReal_one, one_mul]
  · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity), div_mul_cancel₀ _ ha, hw']
  · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hb, hw']

/-- A nuclear map factors through ℓ² with an analysis map whose precomposition with
any operator from a Hilbert space has square-summable Hilbert columns. -/
theorem nuclear_hilbert_factorization [CompleteSpace Y] {U : X →L[𝕜] Y} (hU : IsNuclear U) :
    ∃ (A : X →L[𝕜] ScalarL2 𝕜 ℕ) (B : ScalarL2 𝕜 ℕ →L[𝕜] Y), B.comp A = U ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
        (ι : Type) (b : HilbertBasis ι 𝕜 H) (D : H →L[𝕜] X),
        Summable fun i => ‖A (D (b i))‖ ^ 2 := by
  obtain ⟨f, y, hsum, hrep⟩ := hU
  choose g z hgz hg hz using fun i => balance_rankOne (f i) (y i)
  have hg' : Summable fun i => ‖g i‖ ^ 2 := by simpa only [hg] using hsum
  have hz' : Summable fun i => ‖z i‖ ^ 2 := by simpa only [hz] using hsum
  refine ⟨l2Analysis g hg', l2Synthesis z hz', ?_, fun H _ _ _ ι b D =>
    l2Analysis_hilbertSchmidt b g hg' D⟩
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.comp_apply, l2Synthesis_apply, l2Analysis_apply]
  have hx := (ContinuousLinearMap.apply 𝕜 Y x).hasSum hrep
  change HasSum (fun i => (f i).smulRight (y i) x) (U x) at hx
  rw [← hx.tsum_eq]
  exact tsum_congr fun i => DFunLike.congr_fun (hgz i) x

end ScalarPlusNuclear.Proofs
