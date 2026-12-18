import ScalarPlusNuclear.Proofs.CompactOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section

open Filter Topology
open scoped Classical

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- The block ranks grow quadratically in the base-two logarithm. -/
def blockRank (n : ℕ) : ℕ := 2 ^ (n + 1) ^ 2

theorem blockRank_pos (n : ℕ) : 0 < blockRank n := pow_pos (by decide) _

def blockWeight (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n / Real.sqrt (blockRank n : ℝ)

theorem blockWeight_pos (n : ℕ) : 0 < blockWeight n :=
  div_pos (pow_pos (by norm_num) _) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (blockRank_pos n)))

def diagonalCoefficient (𝕜 : Type) [RCLike 𝕜] (S : Set ℕ) (n : ℕ) : 𝕜 :=
  if n ∈ S then (blockWeight n : 𝕜) else 0

def diagonalBlocks (P : ℕ → Operators 𝕜 X) (S : Set ℕ) : Operators 𝕜 X :=
  ∑' n, diagonalCoefficient 𝕜 S n • P n

theorem summable_diagonalBlocks (P : ℕ → Operators 𝕜 X) (S : Set ℕ)
    {C : ℝ} (hC : 0 ≤ C) (hP : ∀ n, ‖P n‖ ≤ C * Real.sqrt (blockRank n : ℝ)) :
    Summable (fun n => diagonalCoefficient 𝕜 S n • P n) := by
  classical
  apply Summable.of_norm
  have hmaj : Summable (fun n : ℕ => C * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_abs_lt_one (show |(1 / 2 : ℝ)| < 1 by norm_num)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hmaj
  have hr : 0 < Real.sqrt (blockRank n : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (blockRank_pos n))
  by_cases h : n ∈ S
  · simp only [diagonalCoefficient, ite_eq_left h, norm_smul, RCLike.norm_ofReal,
      abs_of_pos (blockWeight_pos n)]
    calc
      blockWeight n * ‖P n‖ ≤ blockWeight n * (C * Real.sqrt (blockRank n : ℝ)) :=
        mul_le_mul_of_nonneg_left (hP n) (blockWeight_pos n).le
      _ = C * (1 / 2 : ℝ) ^ n := by
        unfold blockWeight
        field_simp
  · simp [diagonalCoefficient, h, hC]

theorem isCompactOperator_diagonalBlocks (P : ℕ → Operators 𝕜 X) (S : Set ℕ)
    (hfin : ∀ n, IsFiniteRank (P n))
    (hsum : Summable (fun n => diagonalCoefficient 𝕜 S n • P n)) :
    IsCompactOperator (diagonalBlocks P S) := by
  apply isClosed_setOfPred_isCompactOperator.mem_of_tendsto hsum.hasSum
  apply Eventually.of_forall
  intro s
  change IsCompactOperator (∑ n ∈ s, diagonalCoefficient 𝕜 S n • P n : Operators 𝕜 X)
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact isCompactOperator_zero
  | @insert n s hn ih =>
    rw [Finset.sum_insert hn]
    exact ((isFiniteRank_isCompactOperator (hfin n)).smul _).add ih

omit [CompleteSpace X] in
theorem diagonalBlocks_on_range (P : ℕ → Operators 𝕜 X) (S : Set ℕ)
    (hidem : ∀ n, P n * P n = P n) (horth : ∀ i j, i ≠ j → P i * P j = 0)
    (hsum : Summable (fun n => diagonalCoefficient 𝕜 S n • P n)) (j : ℕ)
    {x : X} (hx : x ∈ LinearMap.range (P j).toLinearMap) :
    diagonalBlocks P S x = diagonalCoefficient 𝕜 S j • x := by
  obtain ⟨y, rfl⟩ := hx
  let ev : Operators 𝕜 X →L[𝕜] X := ContinuousLinearMap.apply 𝕜 X (P j y)
  have he := ev.hasSum hsum.hasSum
  have he₀ (n : ℕ) (hn : n ≠ j) : (diagonalCoefficient 𝕜 S n • P n) (P j y) = 0 := by
    change diagonalCoefficient 𝕜 S n • ((P n * P j) y) = 0
    rw [horth n j hn, zero_apply, smul_zero]
  have hw := hasSum_single j
    (f := fun n => (diagonalCoefficient 𝕜 S n • P n) (P j y)) (fun n hn => he₀ n hn)
  have hxy := he.unique hw
  change diagonalBlocks P S (P j y) = diagonalCoefficient 𝕜 S j • ((P j * P j) y) at hxy
  change diagonalBlocks P S (P j y) = diagonalCoefficient 𝕜 S j • (P j y)
  rwa [hidem j] at hxy

omit [CompleteSpace X] in
theorem operator_pow_on_eigenvector {A : Operators 𝕜 X} {z₀ : 𝕜} {x : X}
    (hx : A x = z₀ • x) (r : ℕ) : (A ^ r) x = z₀ ^ r • x := by
  induction r with
  | zero => simp
  | succ r hr =>
    rw [pow_succ]
    change (A ^ r) (A x) = z₀ ^ (r + 1) • x
    rw [hx, map_smul, hr, smul_smul, pow_succ, mul_comm]

private theorem blockRank_as_rpow (n : ℕ) :
    (blockRank n : ℝ) = (2 : ℝ) ^ ((n : ℝ) + 1) ^ (2 : ℕ) := by
  have he : ((n : ℝ) + 1) ^ (2 : ℕ) = (((n + 1) ^ (2 : ℕ) : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [he, Real.rpow_natCast]
  norm_num [blockRank]

private theorem blockWeight_as_rpow (n : ℕ) :
    blockWeight n = (2 : ℝ) ^ (-(n : ℝ) - ((n : ℝ) + 1) ^ (2 : ℕ) / 2) := by
  have ht : (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  rw [blockWeight, ht, blockRank_as_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

theorem block_eigenvalue_growth (a : ℝ) (ha : 0 < a) (r : ℕ) (hr : 0 < r)
    (p : ℝ) (_hp : 0 < p) (hp' : p < 2 / (r : ℝ)) (B : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, B < (blockRank n : ℝ) * (a * blockWeight n ^ r) ^ p := by
  let δ : ℝ := 1 - (r : ℝ) * p / 2
  let t : ℝ := (r : ℝ) * p
  have hδ : 0 < δ := by
    have h := (lt_div_iff₀ (Nat.cast_pos.mpr hr)).1 hp'
    dsimp [δ]
    linarith [h]
  have hA : 0 < a ^ p := Real.rpow_pos_of_pos ha _
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (B / a ^ p) (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt ((t + K) / δ)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_left _ _).trans hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast ((le_max_right N 1).trans hn)
  have hδn : t + K ≤ δ * n := by
    have hh := (div_lt_iff₀ hδ).1 (hN.trans_le hNn)
    linarith
  have hterm : (blockRank n : ℝ) * (a * blockWeight n ^ r) ^ p =
      a ^ p * (2 : ℝ) ^ (δ * ((n : ℝ) + 1) ^ (2 : ℕ) - (n : ℝ) * t) := by
    rw [Real.mul_rpow ha.le (pow_nonneg (blockWeight_pos n).le _),
      ← Real.rpow_natCast_mul (blockWeight_pos n).le, blockWeight_as_rpow,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), blockRank_as_rpow, mul_left_comm,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 2
    dsimp [δ, t]
    ring
  have hbound : (K : ℝ) ≤ δ * ((n : ℝ) + 1) ^ (2 : ℕ) - (n : ℝ) * t := by
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    calc
      (K : ℝ) ≤ (n : ℝ) * K := le_mul_of_one_le_left (Nat.cast_nonneg _) hn1
      _ ≤ (n : ℝ) * (δ * n - t) := mul_le_mul_of_nonneg_left (by linarith) hn0
      _ = δ * (n : ℝ) ^ (2 : ℕ) - (n : ℝ) * t := by ring
      _ ≤ δ * ((n : ℝ) + 1) ^ (2 : ℕ) - (n : ℝ) * t :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hn0 (by linarith) _) hδ.le) _
  rw [hterm]
  apply ((div_lt_iff₀ hA).1 hK).trans_le
  rw [mul_comm ((2 : ℝ) ^ K), ← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hbound) hA.le

theorem not_eigenvaluesInLp_of_unbounded_eigenblocks
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (T : Module.End ℂ Z) (p : ℝ)
    (E : ℕ → Submodule ℂ Z) (eigen : ℕ → ℂ) (hnonzero : ∀ n, eigen n ≠ 0)
    (heig : ∀ n, ∀ x ∈ E n, T x = eigen n • x)
    (hunbounded : ∀ B : ℝ, ∃ n, B < (Module.finrank ℂ (E n) : ℝ) * ‖eigen n‖ ^ p) :
    ¬ EigenvaluesInLp T p := by
  rintro ⟨hfinite, hs⟩
  obtain ⟨n, hn⟩ := hunbounded
    (∑' z : {z : ℂ // z ≠ 0}, (Module.finrank ℂ (Module.End.maxGenEigenspace T z.val) : ℝ) * ‖z.val‖ ^ p)
  let z : {z : ℂ // z ≠ 0} := ⟨eigen n, hnonzero n⟩
  let _ := hfinite z.val z.property
  have hle : E n ≤ Module.End.maxGenEigenspace T z.val := fun x hx =>
    Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 (heig n x hx))
  have hd : (Module.finrank ℂ (E n) : ℝ) ≤ Module.finrank ℂ (Module.End.maxGenEigenspace T z.val) :=
    Nat.cast_le.mpr (Submodule.finrank_mono hle)
  have hbound := hs.le_tsum z (fun u _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
  exact (not_le_of_gt hn) ((mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg (norm_nonneg _) _)).trans hbound)

end ScalarPlusNuclear.Proofs
