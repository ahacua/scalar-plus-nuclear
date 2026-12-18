import ScalarPlusNuclear.Proofs.GaussianRademacher
import Mathlib.Analysis.PSeries
import Mathlib.Data.Fin.Tuple.Sort

noncomputable section

open MeasureTheory ProbabilityTheory

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem fourth_power_rank_bound {N M Y t K : ℝ} (hN : 0 < N) (hK : 0 ≤ K)
    (_ht : 0 ≤ t) (h₁ : N * t ^ 2 ≤ (M * Y) ^ 2) (h₂ : Y ^ 8 ≤ N * K) :
    t ^ 4 ≤ M ^ 4 * Real.sqrt K / Real.sqrt (N ^ 3) := by
  have h₃ : N ^ 4 * t ^ 8 ≤ M ^ 8 * Y ^ 8 := by
    convert pow_le_pow_left₀ (show 0 ≤ N * t ^ 2 by positivity) h₁ 4 using 1 <;> ring
  have h₄ : N ^ 4 * t ^ 8 ≤ M ^ 8 * (N * K) :=
    h₃.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have h₅ : N ^ 3 * t ^ 8 ≤ M ^ 8 * K := by
    apply le_of_mul_le_mul_left ?_ hN
    convert h₄ using 1 <;> ring
  apply (sq_le_sq₀ (by positivity : 0 ≤ t ^ 4) (by positivity)).1
  rw [div_pow, mul_pow, Real.sq_sqrt hK, Real.sq_sqrt (by positivity)]
  apply (le_div_iff₀ (by positivity : 0 < N ^ 3)).2
  convert h₅ using 1 <;> ring

/-- A Gaussian cotype-two estimate gives Rademacher cotype four. For the
(i)-th largest norm, testing the initial (i+1) vectors and using the
eighth Gaussian moment gives a summable upper bound on its fourth power. -/
theorem exists_rademacher_fourth_bound_of_gaussian {B : ℝ} (hB : 0 ≤ B)
    (hG : ∀ (d : ℕ) (x : Fin d → X),
      Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ B * gaussianMean x) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (x : Fin d → X),
      Real.sqrt (Real.sqrt (∑ i, ‖x i‖ ^ 4)) ≤ C * rademacherMean x := by
  let K := ∫ t : ℝ, |t| ^ 8 ∂gaussianReal 0 1
  have hK : 0 ≤ K := integral_nonneg (fun t => pow_nonneg (abs_nonneg t) _)
  let w (i : ℕ) : ℝ := ((i + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ)
  have hw : Summable w :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num))
  let S := ∑' i, w i
  have hw₀ (i) : 0 ≤ w i := by dsimp [w]; positivity
  have hS : 0 ≤ S := tsum_nonneg hw₀
  let L := B ^ 4 * Real.sqrt K * S
  refine ⟨1 + Real.sqrt (Real.sqrt L), by positivity, ?_⟩
  intro d x
  let R := rademacherMean x
  have hR : 0 ≤ R := by
    rw [show R = rademacherMean x from rfl, rademacherMean_eq_sign_average]
    positivity
  let p := Tuple.sort (fun i => -‖x i‖)
  let z := x ∘ p
  have hmono : Monotone (fun i => -‖z i‖) := by
    change Monotone ((fun i => -‖x i‖) ∘ p)
    exact Tuple.monotone_sort _
  have hterm (i : Fin d) : ‖z i‖ ^ 4 ≤ (B * R) ^ 4 * Real.sqrt K * w i.val := by
    let N := i.val + 1
    have hN : 0 < N := Nat.succ_pos _
    have hNd : N ≤ d := i.isLt
    let e : Fin N ↪ Fin d := (Fin.castLEEmb hNd).trans p.toEmbedding
    let y := x ∘ e
    let U := ∫ g : Hilb ℝ N, ‖WithLp.ofLp g‖ ∂stdGaussian (Hilb ℝ N)
    have hU : 0 ≤ U := integral_nonneg (fun _ => norm_nonneg _)
    have hnorm (j : Fin N) : ‖z i‖ ≤ ‖y j‖ := by
      have hj : Fin.castLE hNd j ≤ i := Nat.le_of_lt_succ j.isLt
      exact neg_le_neg_iff.mp (hmono hj)
    have hlow : (N : ℝ) * ‖z i‖ ^ 2 ≤ ∑ j : Fin N, ‖y j‖ ^ 2 := by
      have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) (fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hnorm j) 2)
      simpa [nsmul_eq_mul] using h
    have hhigh : Real.sqrt (∑ j : Fin N, ‖y j‖ ^ 2) ≤ (B * R) * U := calc
      _ ≤ B * gaussianMean y := hG N y
      _ ≤ B * (U * rademacherMean y) :=
        mul_le_mul_of_nonneg_left (gaussianMean_le_rademacherMean_mul_expected_max y) hB
      _ ≤ B * (U * R) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (rademacherMean_embedding_le x e) hU) hB
      _ = _ := by ring
    have hh : ‖z i‖ ^ 4 ≤ (B * R) ^ 4 * Real.sqrt K / Real.sqrt ((N : ℝ) ^ 3) :=
      fourth_power_rank_bound (by positivity : 0 < (N : ℝ)) hK (norm_nonneg _)
        (hlow.trans ((Real.sqrt_le_iff).mp hhigh).2) (stdGaussian_expected_max_pow_eight_le N)
    have hden : Real.sqrt ((N : ℝ) ^ 3) = (N : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hden, div_eq_mul_inv, ← Real.rpow_neg (by positivity)] at hh
    exact hh
  have hsum : (∑ i : Fin d, ‖x i‖ ^ 4) ≤ L * R ^ 4 := by
    calc
      _ = ∑ i : Fin d, ‖z i‖ ^ 4 := (Equiv.sum_comp p (fun i => ‖x i‖ ^ 4)).symm
      _ ≤ ∑ i : Fin d, (B * R) ^ 4 * Real.sqrt K * w i.val :=
        Finset.sum_le_sum (fun i _ => hterm i)
      _ = (B * R) ^ 4 * Real.sqrt K * (∑ i : Fin d, w i.val) := by rw [Finset.mul_sum]
      _ ≤ (B * R) ^ 4 * Real.sqrt K * S := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Fin.sum_univ_eq_sum_range]
        exact hw.sum_le_tsum _ (fun i _ => hw₀ i)
      _ = _ := by dsimp [L]; ring
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hs := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hsum)
  rw [Real.sqrt_mul hL, Real.sqrt_mul (Real.sqrt_nonneg _),
    show R ^ 4 = (R ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq hR] at hs
  linarith

end ScalarPlusNuclear.Proofs
