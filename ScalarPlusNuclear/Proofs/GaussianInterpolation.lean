import ScalarPlusNuclear.Proofs.GaussianComparisonStein
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ScalarPlusNuclear.Proofs

variable {ι : Type} [Fintype ι] [Nonempty ι]

private theorem norm_mul_cos_add_mul_sin_le (t u v : ℝ) :
    ‖Real.cos t * u + Real.sin t * v‖ ≤ ‖u‖ + ‖v‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Real.norm_eq_abs (Real.cos t)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one t)
  · rw [norm_mul, Real.norm_eq_abs (Real.sin t)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one t)

theorem gaussianComparisonMaximum_integral_le {n : ℕ}
    (u v : ι → Fin (n + 1) → ℝ) (m : ι → ℝ) {β : ℝ} (hβ : 0 < β)
    (horth : ∀ i j, ∑ l, u i l * v j l = 0)
    (hinc : ∀ i j, ∑ l, (u i l - u j l) ^ 2 ≤ ∑ l, (v i l - v j l) ^ 2) :
    let P := Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)
    (∫ z, gaussianComparisonMaximum β (gaussianAffineFamily u m z) ∂P) ≤
      ∫ z, gaussianComparisonMaximum β (gaussianAffineFamily v m z) ∂P := by
  intro P
  let a (t : ℝ) (i : ι) (l : Fin (n + 1)) := Real.cos t * u i l + Real.sin t * v i l
  let b (t : ℝ) (i : ι) (l : Fin (n + 1)) := -Real.sin t * u i l + Real.cos t * v i l
  let B (z : Fin (n + 1) → ℝ) (i : ι) := ‖m i‖ + ∑ l, (‖u i l‖ + ‖v i l‖) * ‖z l‖
  let L (z : Fin (n + 1) → ℝ) := ∑ i, B z i
  let F (t : ℝ) (z : Fin (n + 1) → ℝ) := gaussianComparisonMaximum β (gaussianAffineFamily (a t) m z)
  let D (t : ℝ) (z : Fin (n + 1) → ℝ) :=
    ∑ i, gaussianComparisonWeight β (gaussianAffineFamily (a t) m z) i * (∑ l, b t i l * z l)
  have hB (z : Fin (n + 1) → ℝ) (i : ι) : 0 ≤ B z i := by dsimp [B]; positivity
  have hL (z : Fin (n + 1) → ℝ) (i : ι) : B z i ≤ L z :=
    Finset.single_le_sum (fun j _ => hB z j) (Finset.mem_univ i)
  have hLint : Integrable L P := by
    refine integrable_finsetSum _ fun i _ => (integrable_const _).add ?_
    exact integrable_finsetSum _ fun l _ => (integrable_gaussianPi_coordinate l).norm.const_mul _
  have ha (t : ℝ) (z : Fin (n + 1) → ℝ) (i : ι) :
      ‖gaussianAffineFamily (a t) m z i‖ ≤ B z i := by
    refine (norm_add_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans ?_) _)
    apply Finset.sum_le_sum
    intro l _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_mul_cos_add_mul_sin_le t _ _) (norm_nonneg _)
  have hb (t : ℝ) (i : ι) (l : Fin (n + 1)) : ‖b t i l‖ ≤ ‖u i l‖ + ‖v i l‖ := by
    change ‖-Real.sin t * u i l + Real.cos t * v i l‖ ≤ _
    refine (norm_add_le (-Real.sin t * u i l) (Real.cos t * v i l)).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_neg, Real.norm_eq_abs (Real.sin t)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one t)
    · rw [norm_mul, Real.norm_eq_abs (Real.cos t)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one t)
  have hD_bound (t : ℝ) (z : Fin (n + 1) → ℝ) : ‖D t z‖ ≤ L z := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Real.norm_of_nonneg (gaussianComparisonWeight_nonneg _ _ _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (gaussianComparisonWeight_le_one _ _ _)).trans ?_
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)).trans
      (le_add_of_nonneg_left (norm_nonneg (m i)))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb t i l) (norm_nonneg _)
  have hdiff (t : ℝ) (z : Fin (n + 1) → ℝ) : HasDerivAt (fun s => F s z) (D t z) t := by
    apply hasDerivAt_gaussianComparisonMaximum hβ.ne'
    intro i
    have h : HasDerivAt (fun s => ∑ l, a s i l * z l) (∑ l, b t i l * z l) t :=
      HasDerivAt.fun_sum fun l _ => (((Real.hasDerivAt_cos t).mul_const (u i l)).add
        ((Real.hasDerivAt_sin t).mul_const (v i l))).mul_const (z l)
    exact h.const_add (m i)
  have hcontF (t : ℝ) : Continuous (F t) :=
    (continuous_gaussianComparisonMaximum β).comp (continuous_gaussianAffineFamily (a t) m)
  have hcontD (t : ℝ) : Continuous (D t) := by
    refine continuous_finsetSum _ fun i _ => (continuous_gaussianComparisonWeight β i |>.comp
      (continuous_gaussianAffineFamily (a t) m)).mul ?_
    exact continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_apply l)
  have hFint (t : ℝ) : Integrable (F t) P := by
    let k := Real.log (Fintype.card ι) / β
    have hk : 0 ≤ k := div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) hβ.le
    refine (hLint.add (integrable_const k)).mono' (hcontF t).aestronglyMeasurable ?_
    apply ae_of_all
    intro z
    change ‖F t z‖ ≤ L z + k
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · let i : ι := Classical.choice ‹Nonempty ι›
      calc
        -(L z + k) ≤ -(B z i) := by linarith [hL z i]
        _ ≤ gaussianAffineFamily (a t) m z i := (abs_le.mp (ha t z i)).1
        _ ≤ F t z := le_gaussianComparisonMaximum hβ _ i
    · exact gaussianComparisonMaximum_le hβ fun i =>
        (le_abs_self _).trans ((ha t z i).trans (hL z i))
  have hΦ (t : ℝ) : HasDerivAt (fun s => ∫ z, F s z ∂P) (∫ z, D t z ∂P) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) (by simp)
      (Eventually.of_forall fun s => (hcontF s).aestronglyMeasurable) (hFint t)
      (hcontD t).aestronglyMeasurable (ae_of_all _ fun z s _ => hD_bound s z) hLint
      (ae_of_all _ fun z s _ => hdiff s z)).2
  have hinc' {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi / 2)) (i j : ι) :
      0 ≤ ∑ l, (b t i l - b t j l) * (a t i l - a t j l) := by
    have hcross : ∑ l, (u i l - u j l) * (v i l - v j l) = 0 := by
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, horth, sub_zero]
    have heq (l : Fin (n + 1)) : (b t i l - b t j l) * (a t i l - a t j l) =
        (Real.sin t * Real.cos t) * ((v i l - v j l) ^ 2 - (u i l - u j l) ^ 2) +
        (Real.cos t ^ 2 - Real.sin t ^ 2) * ((u i l - u j l) * (v i l - v j l)) := by
      dsimp [a, b]
      ring
    simp_rw [heq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hcross,
      mul_zero, add_zero]
    have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos])
    have hcos : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    exact mul_nonneg (mul_nonneg hsin hcos) (sub_nonneg.mpr (hinc i j))
  have hmono : MonotoneOn (fun s => ∫ z, F s z ∂P) (Set.Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun t => (hΦ t).continuousAt).continuousOn
      (fun t _ => (hΦ t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hΦ t).deriv]
    exact gaussianComparisonWeight_integral_nonneg (a t) (b t) m hβ.le
      (hinc' (interior_subset ht))
  have hπ : 0 ≤ Real.pi / 2 := by positivity
  simpa [F, a] using hmono (show (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) from ⟨le_rfl, hπ⟩)
    (show Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) from ⟨hπ, le_rfl⟩) hπ

private theorem integrable_gaussianAffineFamily_maximum {n : ℕ} (a : ι → Fin n → ℝ) (m : ι → ℝ) :
    Integrable (fun z => Finset.univ.sup' Finset.univ_nonempty (gaussianAffineFamily a m z))
      (Measure.pi fun _ => gaussianReal 0 1) := by
  let A (z : Fin n → ℝ) (i : ι) := gaussianAffineFamily a m z i
  have hcont (i : ι) : Continuous (fun z => A z i) :=
    (continuous_apply i).comp (continuous_gaussianAffineFamily a m)
  have hint (i : ι) : Integrable (fun z => A z i) (Measure.pi fun _ => gaussianReal 0 1) :=
    (integrable_const _).add (integrable_finsetSum _ fun l _ =>
      (integrable_gaussianPi_coordinate l).const_mul (a i l))
  refine (integrable_finsetSum Finset.univ fun i _ => (hint i).norm).mono'
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ => hcont i).aestronglyMeasurable ?_
  apply ae_of_all
  intro z
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (A z)
  change ‖Finset.univ.sup' Finset.univ_nonempty (A z)‖ ≤ ∑ i, ‖A z i‖
  rw [heq]
  exact Finset.single_le_sum (fun j _ => norm_nonneg (A z j)) hi

/-- Finite Sudakov–Fernique comparison, allowing a common deterministic mean
at each index. The two families are represented in orthogonal coordinates of
a single standard Gaussian. -/
theorem gaussianAffineFamily_integral_maximum_le {n : ℕ}
    (u v : ι → Fin (n + 1) → ℝ) (m : ι → ℝ)
    (horth : ∀ i j, ∑ l, u i l * v j l = 0)
    (hinc : ∀ i j, ∑ l, (u i l - u j l) ^ 2 ≤ ∑ l, (v i l - v j l) ^ 2) :
    let P := Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)
    (∫ z, Finset.univ.sup' Finset.univ_nonempty (gaussianAffineFamily u m z) ∂P) ≤
      ∫ z, Finset.univ.sup' Finset.univ_nonempty (gaussianAffineFamily v m z) ∂P := by
  intro P
  apply le_of_forall_pos_le_add
  intro ε hε
  let c := Real.log (Fintype.card ι)
  have hc : 0 ≤ c := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  let β := (c + 1) / ε
  have hβ : 0 < β := div_pos (by linarith) hε
  have hδ : c / β ≤ ε := by
    rw [div_le_iff₀ hβ]
    have heq : ε * β = c + 1 := by dsimp [β]; field_simp
    rw [heq]
    linarith
  let A (a : ι → Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℝ) :=
    Finset.univ.sup' Finset.univ_nonempty (gaussianAffineFamily a m z)
  let F (a : ι → Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℝ) :=
    gaussianComparisonMaximum β (gaussianAffineFamily a m z)
  have hlo (a : ι → Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℝ) : A a z ≤ F a z :=
    Finset.sup'_le _ _ fun i _ => le_gaussianComparisonMaximum hβ _ i
  have hhi (a : ι → Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℝ) : F a z ≤ A a z + c / β :=
    gaussianComparisonMaximum_le hβ fun i => Finset.le_sup' _ (Finset.mem_univ i)
  have hA (a : ι → Fin (n + 1) → ℝ) : Integrable (A a) P := integrable_gaussianAffineFamily_maximum a m
  have hF (a : ι → Fin (n + 1) → ℝ) : Integrable (F a) P := by
    refine ((hA a).norm.add (integrable_const (c / β))).mono'
      ((continuous_gaussianComparisonMaximum β).comp
        (continuous_gaussianAffineFamily a m)).aestronglyMeasurable ?_
    refine ae_of_all _ fun z => ?_
    change ‖F a z‖ ≤ ‖A a z‖ + c / β
    simp only [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [hlo a z, (neg_abs_le (A a z)), div_nonneg hc hβ.le]
    · exact (hhi a z).trans (add_le_add_left (le_abs_self _) _)
  change (∫ z, A u z ∂P) ≤ (∫ z, A v z ∂P) + ε
  calc
    _ ≤ ∫ z, F u z ∂P := integral_mono (hA u) (hF u) (hlo u)
    _ ≤ ∫ z, F v z ∂P := gaussianComparisonMaximum_integral_le u v m hβ horth hinc
    _ ≤ ∫ z, (A v z + c / β) ∂P :=
      integral_mono (hF v) ((hA v).add (integrable_const _)) (hhi v)
    _ ≤ _ := by
      rw [integral_add (hA v) (integrable_const _), integral_const]
      simpa using add_le_add_right hδ (∫ z, A v z ∂P)

end ScalarPlusNuclear.Proofs
