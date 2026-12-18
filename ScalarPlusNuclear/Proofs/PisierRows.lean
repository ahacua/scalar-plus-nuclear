import ScalarPlusNuclear.Proofs.PisierIteration
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {E Y ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ι]

/-- Scalar rows dominating the output norm give a bound in the summing norm. -/
theorem piTwoBound_of_rows (T : E →L[ℝ] Y) (f : ι → Dual ℝ E)
    (hT : ∀ x, ‖T x‖ ^ 2 ≤ ∑ j, f j x ^ 2) :
    PiTwoBound T (Real.sqrt (∑ j, ‖f j‖ ^ 2)) := by
  refine ⟨Real.sqrt_nonneg _, fun d L hL => Real.sqrt_le_sqrt ?_⟩
  calc
    _ ≤ ∑ i : Fin d, ∑ j, f j (L (unitVec ℝ i)) ^ 2 := Finset.sum_le_sum fun i _ => hT _
    _ = ∑ j, ∑ i : Fin d, f j (L (unitVec ℝ i)) ^ 2 := Finset.sum_comm
    _ ≤ _ := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h := ((f j).opNorm_comp_le L).trans (mul_le_of_le_one_right (norm_nonneg _) hL)
      have hs := pow_le_pow_left₀ (norm_nonneg ((f j).comp L)) h 2
      rw [(EuclideanSpace.basisFun (Fin d) ℝ).norm_dual ((f j).comp L)] at hs
      simpa only [EuclideanSpace.basisFun_apply, unitVec, ContinuousLinearMap.comp_apply] using hs

/-- A finite real rank-one expansion has its Cauchy–Schwarz nuclear bound. -/
theorem nuclearBound_of_finite_rows (f : ι → Dual ℝ E) (y : ι → Y) :
    NuclearBound (∑ i, (f i).smulRight (y i))
      (Real.sqrt (∑ i, ‖f i‖ ^ 2) * Real.sqrt (∑ i, ‖y i‖ ^ 2)) := by
  classical
  let e : ι → ℕ := Fin.val ∘ Fintype.equivFin ι
  have he : Function.Injective e := Fin.val_injective.comp (Fintype.equivFin ι).injective
  let u := Function.extend e f (fun _ => 0)
  let v := Function.extend e y (fun _ => 0)
  have hu (i : ι) : u (e i) = f i := he.extend_apply f (fun _ => 0) i
  have hv (i : ι) : v (e i) = y i := he.extend_apply y (fun _ => 0) i
  have hz (n : ℕ) (hn : n ∉ Set.range e) : u n = 0 ∧ v n = 0 :=
    ⟨Function.extend_apply' f (fun _ => 0) n hn, Function.extend_apply' y (fun _ => 0) n hn⟩
  have hcost : HasSum (fun n => ‖u n‖ * ‖v n‖) (∑ i, ‖f i‖ * ‖y i‖) := by
    apply (he.hasSum_iff (fun n hn => by simp [(hz n hn).1])).mp
    simpa only [Function.comp_def, hu, hv] using hasSum_fintype (fun i => ‖f i‖ * ‖y i‖)
  have hsum : HasSum (fun n => (u n).smulRight (v n)) (∑ i, (f i).smulRight (y i)) := by
    apply (he.hasSum_iff (fun n hn => by simp [(hz n hn).1])).mp
    simpa only [Function.comp_def, hu, hv] using hasSum_fintype (fun i => (f i).smulRight (y i))
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), fun ε hε =>
    ⟨u, v, ⟨hcost.summable, hsum⟩, ?_⟩⟩
  rw [hcost.tsum_eq]
  exact (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_lt (lt_add_of_pos_right _ hε)

/-- The continuous analysis map whose coordinates are the given scalar rows. -/
def finiteRowsAnalysis (f : ι → Dual ℝ E) : E →L[ℝ] EuclideanSpace ℝ ι :=
  let L : E →ₗ[ℝ] EuclideanSpace ℝ ι := ((WithLp.linearEquiv 2 ℝ _).symm.toLinearMap).comp
    (LinearMap.pi fun i => (f i).toLinearMap)
  L.mkContinuous (Real.sqrt (∑ i, ‖f i‖ ^ 2)) fun x => by
    change ‖(WithLp.toLp 2 (fun i => f i x) : EuclideanSpace ℝ ι)‖ ≤ _
    rw [PiLp.norm_eq_of_L2]
    calc
      _ ≤ Real.sqrt (∑ i, (‖f i‖ * ‖x‖) ^ 2) := Real.sqrt_le_sqrt <| Finset.sum_le_sum fun i _ => by
        exact pow_le_pow_left₀ (norm_nonneg _) ((f i).le_opNorm x) 2
      _ = _ := by
        simp only [mul_pow, ← Finset.sum_mul, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sqrt_sq (norm_nonneg _)]

theorem finiteRowsAnalysis_eval (f : ι → Dual ℝ E) (x : E) (i : ι) :
    finiteRowsAnalysis f x i = f i x := rfl

private def finiteRowsSynthesis (y : ι → Y) : EuclideanSpace ℝ ι →L[ℝ] Y :=
  ∑ i, (EuclideanSpace.proj i).smulRight (y i)

private theorem finiteRowsSynthesis_eval (y : ι → Y) (z : EuclideanSpace ℝ ι) :
    finiteRowsSynthesis y z = ∑ i, z i • y i := by
  simp only [finiteRowsSynthesis, sum_apply, ContinuousLinearMap.smulRight_apply]
  rfl

/-- A finite row factorization with an analysis estimate testing arbitrary
inputs. The analysis estimate may come from an L² multiplier. -/
def finiteRowsFactorization (u f : ι → Dual ℝ E) (v y : ι → Y)
    (h : ∀ x, (∑ j, u j x ^ 2) ≤ ∑ j, f j x ^ 2)
    (h' : ∀ g : Dual ℝ Y, (∑ j, g (v j) ^ 2) ≤ ∑ j, g (y j) ^ 2) :
    FiniteHilbertFactorization E Y where
  hilbert := ⟨EuclideanSpace ℝ ι⟩
  finite := inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ ι))
  first := finiteRowsAnalysis u
  second := finiteRowsSynthesis v
  firstBound := Real.sqrt (∑ j, ‖f j‖ ^ 2)
  secondBound := Real.sqrt (∑ j, ‖y j‖ ^ 2)
  firstSumming := piTwoBound_of_rows _ f fun x => by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [finiteRowsAnalysis_eval] using h x
  secondAdjointSumming := by
    classical
    let eval (j : ι) : Dual ℝ (Dual ℝ Y) := ContinuousLinearMap.apply ℝ ℝ (y j)
    have hy (j : ι) : finiteRowsSynthesis v ((EuclideanSpace.basisFun ι ℝ) j) = v j := by
      rw [finiteRowsSynthesis_eval, Finset.sum_eq_single j]
      · simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      · intro k _ hk
        simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single, hk]
      · simp
    have hb := piTwoBound_of_rows (realAdjoint (finiteRowsSynthesis v)) eval (fun g => by
      rw [(EuclideanSpace.basisFun ι ℝ).norm_dual]
      change (∑ j, g (finiteRowsSynthesis v ((EuclideanSpace.basisFun ι ℝ) j)) ^ 2) ≤
        ∑ j, g (y j) ^ 2
      simpa only [hy] using h' g)
    refine ⟨Real.sqrt_nonneg _, fun d L hL => (hb.2 d L hL).trans ?_⟩
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) ((eval j).opNorm_le_bound (norm_nonneg _) fun g => by
        simpa [eval, mul_comm] using g.le_opNorm (y j)) 2)

theorem finiteRowsFactorization_operator (u f : ι → Dual ℝ E) (v y : ι → Y)
    (h : ∀ x, (∑ j, u j x ^ 2) ≤ ∑ j, f j x ^ 2)
    (h' : ∀ g : Dual ℝ Y, (∑ j, g (v j) ^ 2) ≤ ∑ j, g (y j) ^ 2) :
    (finiteRowsFactorization u f v y h h').operator = ∑ i, (u i).smulRight (v i) := by
  ext x
  simp only [FiniteHilbertFactorization.operator, finiteRowsFactorization]
  change finiteRowsSynthesis v (finiteRowsAnalysis u x) = _
  simp only [finiteRowsSynthesis_eval, finiteRowsAnalysis_eval, sum_apply,
    ContinuousLinearMap.smulRight_apply]

end ScalarPlusNuclear.Proofs
