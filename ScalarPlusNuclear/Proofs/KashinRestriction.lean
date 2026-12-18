import ScalarPlusNuclear.Proofs.Blocks

noncomputable section

open scoped BigOperators

namespace ScalarPlusNuclear.Proofs

def restrictCoordinates {N : ℕ} (s : Finset (Fin N)) (x : Coordinates N) : Coordinates N :=
  fun t => if t ∈ s then x t else 0

/-- A coordinate mask contributes at most the square root of its density to the mean. -/
theorem meanL1_restrictCoordinates_le {N : ℕ} (s : Finset (Fin N)) (x : Coordinates N) :
    meanL1 (restrictCoordinates s x) ≤
      Real.sqrt ((s.card : ℝ) / N) * Real.sqrt (meanPair x x) := by
  let u : Coordinates N := fun t => |x t|
  let m : Coordinates N := fun t => if t ∈ s then 1 else 0
  have hL : meanPair u m = meanL1 (restrictCoordinates s x) := by
    unfold meanPair meanL1
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t ∈ s <;> simp [u, m, restrictCoordinates, ht]
  have hu : meanPair u u = meanPair x x := by
    unfold meanPair
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    dsimp [u]
    rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
  have hm : meanPair m m = (s.card : ℝ) / N := by
    unfold meanPair
    congr 1
    have hm' (t : Fin N) : m t * m t = if t ∈ s then (1 : ℝ) else 0 := by
      by_cases ht : t ∈ s <;> simp [m, ht]
    simp only [hm', ← Finset.sum_filter]
    simp
  apply (sq_le_sq₀ (meanL1_nonneg _) (by positivity)).1
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (meanPair_nonneg x), mul_comm]
  rw [← hL, ← hu, ← hm]
  exact meanPair_sq_le u m

theorem meanL1_restrictCoordinates_compl {N : ℕ} (s : Finset (Fin N)) (x : Coordinates N) :
    meanL1 (restrictCoordinates s x) + meanL1 (restrictCoordinates sᶜ x) = meanL1 x := by
  unfold meanL1
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t ∈ s <;> simp [restrictCoordinates, ht]

/-- A Kashin lower bound survives deletion of sufficiently few coordinates.
The left side still uses the normalization of the original coordinates. -/
theorem kashin_restrictCoordinates {N : ℕ} (s : Finset (Fin N)) (x : Coordinates N)
    {c : ℝ} (hx : c * Real.sqrt (meanPair x x) ≤ meanL1 x)
    (hs : Real.sqrt (((sᶜ).card : ℝ) / N) ≤ c / 2) :
    (c / 2) * Real.sqrt (meanPair x x) ≤ meanL1 (restrictCoordinates s x) := by
  have hdeleted := (meanL1_restrictCoordinates_le sᶜ x).trans
    (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _))
  have hsum := meanL1_restrictCoordinates_compl s x
  linarith

theorem meanL1_le_sqrt_meanPair {N : ℕ} (x : Coordinates N) :
    meanL1 x ≤ Real.sqrt (meanPair x x) := by
  have hd : ((Finset.univ : Finset (Fin N)).card : ℝ) / N ≤ 1 := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact div_self_le_one _
  have hb := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hd) (Real.sqrt_nonneg (meanPair x x))
  have hmask : restrictCoordinates Finset.univ x = x := by
    ext t
    simp [restrictCoordinates]
  have h := meanL1_restrictCoordinates_le Finset.univ x
  rw [hmask] at h
  exact h.trans (by simpa only [Real.sqrt_one, one_mul] using hb)

theorem sqrt_meanPair_add_le {N : ℕ} (x y : Coordinates N) :
    Real.sqrt (meanPair (x + y) (x + y)) ≤
      Real.sqrt (meanPair x x) + Real.sqrt (meanPair y y) := by
  have hxy : |meanPair x y| ≤ Real.sqrt (meanPair x x) * Real.sqrt (meanPair y y) := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).1
    rw [sq_abs, mul_pow, Real.sq_sqrt (meanPair_nonneg x), Real.sq_sqrt (meanPair_nonneg y)]
    exact meanPair_sq_le x y
  have hadd : meanPair (x + y) (x + y) = meanPair x x + meanPair y y + 2 * meanPair x y := by
    unfold meanPair
    simp only [Pi.add_apply]
    have h (t : Fin N) : (x t + y t) * (x t + y t) = x t * x t + y t * y t + 2 * (x t * y t) := by
      ring
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
  rw [Real.sq_sqrt (meanPair_nonneg _), hadd]
  nlinarith [Real.sq_sqrt (meanPair_nonneg x), Real.sq_sqrt (meanPair_nonneg y),
    (le_abs_self (meanPair x y)).trans hxy]

/-- A sparse vector stays a definite distance from a subspace satisfying a Kashin bound. -/
theorem kashin_sparse_residual {N : ℕ} (s : Finset (Fin N)) (z w : Coordinates N)
    {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) (hz : restrictCoordinates s z = z)
    (hw : (c / 2) * Real.sqrt (meanPair w w) ≤ meanL1 w)
    (hs : Real.sqrt ((s.card : ℝ) / N) ≤ c / 4) :
    (c / 8) * Real.sqrt (meanPair z z) ≤ Real.sqrt (meanPair (z - w) (z - w)) := by
  let r := z - w
  have hsum : w + r = z := by
    dsimp [r]
    abel
  have htri := sqrt_meanPair_add_le w r
  rw [hsum] at htri
  have hL₁ : meanL1 w ≤ meanL1 z + meanL1 r := by
    have hadd : z + -r = w := by dsimp [r]; abel
    have h := map_add_le_add (meanL1Seminorm N) z (-r)
    change meanL1 (z + -r) ≤ meanL1 z + meanL1 (-r) at h
    rw [hadd] at h
    have hr : meanL1 (-r) = meanL1 r := by simp [meanL1]
    simpa only [hr] using h
  have hsparse := (meanL1_restrictCoordinates_le s z).trans
    (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _))
  rw [hz] at hsparse
  change (c / 8) * Real.sqrt (meanPair z z) ≤ Real.sqrt (meanPair r r)
  have hleft := mul_le_mul_of_nonneg_left htri (div_nonneg hc (by norm_num : 0 ≤ (2 : ℝ)))
  have hright := mul_le_mul_of_nonneg_right
    (show c / 2 + 1 ≤ 2 by linarith) (Real.sqrt_nonneg (meanPair r r))
  linarith [meanL1_le_sqrt_meanPair r]

end ScalarPlusNuclear.Proofs
