import ScalarPlusNuclear.Current
import ScalarPlusNuclear.Proofs.PowerQuotients

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- The pointwise equality of the operator ideals identifies their algebraic powers. -/
theorem current_nuclearPower_eq_compactPower (hX : SectionNineHypotheses 𝕜 X) (r : ℕ) :
    Current.NuclearPower 𝕜 X r = CompactPower 𝕜 X r := by
  have h : (IsNuclear : Operators 𝕜 X → Prop) = fun T : Operators 𝕜 X => IsCompactOperator T :=
    funext fun T => propext (compact_approximable_nuclear hX T).2.symm
  change AlgebraicPower IsNuclear r = AlgebraicPower (fun T => IsCompactOperator T) r
  rw [h]

theorem current_approximablePower_eq_compactPower (hX : SectionNineHypotheses 𝕜 X) (r : ℕ) :
    AlgebraicPower (𝕜 := 𝕜) (X := X) IsApproximable r = CompactPower 𝕜 X r := by
  have h : (IsApproximable : Operators 𝕜 X → Prop) = fun T : Operators 𝕜 X => IsCompactOperator T :=
    funext fun T => propext (compact_approximable_nuclear hX T).1
  change AlgebraicPower IsApproximable r = AlgebraicPower (fun T => IsCompactOperator T) r
  rw [h]

theorem current_nuclearPower_mem_one_iff (hX : SectionNineHypotheses 𝕜 X) (T : Operators 𝕜 X) :
    T ∈ Current.NuclearPower 𝕜 X 1 ↔ IsNuclear T := by
  rw [current_nuclearPower_eq_compactPower hX 1]
  refine ⟨fun hT => isCompactOperator_isNuclear hX (compactPower_subset_compact Nat.one_pos hT), ?_⟩
  intro hT
  simpa only [pow_one] using pow_mem_compactPower T (isNuclear_isCompactOperator hT) 1

private theorem current_powerConclusion_of_previous
    (hX : Current.SectionFiveHypotheses 𝕜 X)
    (hQuotients : ScalarPlusNuclear.PowerQuotients 𝕜)
    (inLp : Operators 𝕜 X → ℝ → Prop)
    (hSharp : ∃ S : Operators 𝕜 X, IsCompactOperator S ∧
      ∀ r : ℕ, 0 < r → ∀ p : ℝ, 0 < p → p < 2 / (r : ℝ) → ¬ inLp (S ^ r) p)
    (hSpectral : ∀ r : ℕ, 0 < r → ∀ T ∈ CompactPower 𝕜 X r, inLp T (2 / (r : ℝ))) :
    Current.PowerConclusion inLp := by
  constructor
  · intro r hr
    have h := hQuotients X hX.2 r hr
    rw [current_nuclearPower_eq_compactPower hX.2 r,
      current_nuclearPower_eq_compactPower hX.2 (r + 1)]
    exact ⟨h.1, h.2.2.2 hX.1⟩
  · obtain ⟨S, hS, hSsharp⟩ := hSharp
    refine ⟨S, isCompactOperator_isNuclear hX.2 hS, fun r hr => ⟨hSsharp r hr, ?_, ?_⟩⟩
    · rw [current_nuclearPower_eq_compactPower hX.2 r]
      exact pow_mem_compactPower S hS r
    · rw [current_nuclearPower_eq_compactPower hX.2 (r + 1)]
      intro h
      apply hSsharp r hr (2 / ((r + 1 : ℕ) : ℝ)) (by positivity)
      · apply div_lt_div_of_pos_left (by norm_num) (Nat.cast_pos.mpr hr)
        exact_mod_cast Nat.lt_succ_self r
      · exact hSpectral (r + 1) (Nat.succ_pos _) _ h

theorem currentTheorem53Real : ScalarPlusNuclear.Current.Theorem53Real := by
  intro X _ _ _ hX
  exact current_powerConclusion_of_previous hX theorem93.1.1 RealEigenvaluesInLp
    (theorem93.1.2 X hX.2)
    (fun _ hr _ hT => realEigenvaluesInLp_of_mem_compactPower lemma92 hX.2 hr hT)

theorem currentTheorem53Complex : ScalarPlusNuclear.Current.Theorem53Complex := by
  intro X _ _ _ hX
  exact current_powerConclusion_of_previous hX theorem93.2.1
    (fun T => EigenvaluesInLp T.toLinearMap) (theorem93.2.2 X hX.2)
    (fun _ hr _ hT => eigenvaluesInLp_of_mem_compactPower lemma92 hX.2 hr hT)

theorem currentTheorem53 : ScalarPlusNuclear.Current.Theorem53 :=
  ⟨currentTheorem53Real, currentTheorem53Complex⟩

theorem current_properSquares_at (hX : SectionNineHypotheses 𝕜 X)
    {inLp : Operators 𝕜 X → ℝ → Prop} (hPowers : Current.PowerConclusion inLp) :
    (CompactPower 𝕜 X 2 < CompactPower 𝕜 X 1) ∧
    (AlgebraicPower (𝕜 := 𝕜) (X := X) IsApproximable 2 <
      AlgebraicPower (𝕜 := 𝕜) (X := X) IsApproximable 1) ∧
    (Current.NuclearPower 𝕜 X 2 < Current.NuclearPower 𝕜 X 1) := by
  have hN : Current.NuclearPower 𝕜 X 2 < Current.NuclearPower 𝕜 X 1 := by
    refine lt_iff_le_not_ge.mpr ⟨(hPowers.1 1 Nat.one_pos).1, fun hle => ?_⟩
    obtain ⟨S, _, hs⟩ := hPowers.2
    obtain ⟨_, hmem, hnot⟩ := hs 1 Nat.one_pos
    exact hnot (hle hmem)
  have hK : CompactPower 𝕜 X 2 < CompactPower 𝕜 X 1 := by
    simpa only [current_nuclearPower_eq_compactPower hX] using hN
  refine ⟨hK, ?_, hN⟩
  rw [current_approximablePower_eq_compactPower hX, current_approximablePower_eq_compactPower hX]
  exact hK

theorem currentProperSquaresReal : ScalarPlusNuclear.Current.ProperSquares ℝ := by
  intro X _ _ _ hX
  exact current_properSquares_at hX.2 (currentTheorem53Real X hX)

theorem currentProperSquaresComplex : ScalarPlusNuclear.Current.ProperSquares ℂ := by
  intro X _ _ _ hX
  exact current_properSquares_at hX.2 (currentTheorem53Complex X hX)

end ScalarPlusNuclear.Proofs
