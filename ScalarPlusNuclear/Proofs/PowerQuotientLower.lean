import ScalarPlusNuclear.Proofs.CompactPowers
import ScalarPlusNuclear.Proofs.DiagonalBlocks
import ScalarPlusNuclear.Proofs.DisjointProjections
import ScalarPlusNuclear.Proofs.EigenblockBounds
import ScalarPlusNuclear.Proofs.PowerCardinality
import ScalarPlusNuclear.Proofs.PowerQuotientIndependence
import ScalarPlusNuclear.Proofs.CompactPowerSpectral

noncomputable section

open Set Cardinal

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- Almost-disjoint diagonal families are independent in the algebraic quotient once the
next power has the required spectral bound on its eigenblocks. -/
theorem continuum_le_powerQuotientDimension_of_boundedEigenblocks
    (hX : SectionNineHypotheses 𝕜 X) {r : ℕ} (hr : 0 < r)
    (hBound : ∀ T ∈ CompactPower 𝕜 X (r + 1), HasBoundedEigenblocks T (2 / ((r + 1 : ℕ) : ℝ))) :
    Cardinal.continuum ≤ QuotientDimension (CompactPower 𝕜 X r) (CompactPower 𝕜 X (r + 1)) := by
  classical
  obtain ⟨P, hp, hfin, hdim, horth, hnorm⟩ := exists_disjoint_projections hX.1 blockRank blockRank_pos
  let E (j : ℕ) := LinearMap.range (P j).toLinearMap
  let v (α : Branch) : Operators 𝕜 X := diagonalBlocks P (prefixIndices α)
  have hsum (α : Branch) := summable_diagonalBlocks P (prefixIndices α) (by norm_num) hnorm
  have hCompact (α : Branch) : IsCompactOperator (v α) :=
    isCompactOperator_diagonalBlocks _ _ hfin (hsum α)
  let p : ℝ := 2 / ((r + 1 : ℕ) : ℝ)
  have hpPos : 0 < p := by dsimp [p]; positivity
  have hpLt : p < 2 / (r : ℝ) := by
    apply div_lt_div_of_pos_left (by norm_num) (Nat.cast_pos.mpr hr)
    exact_mod_cast Nat.lt_succ_self r
  rw [← branch_cardinality]
  apply powerQuotient_cardinal_of_diagonal_family p prefixIndices prefixIndices_infinite
    (fun _ _ => prefixIndices_inter_finite) E hfin blockWeight blockWeight_pos v hCompact ?_ ?_ ?_ hBound
  · intro α j hj x hx
    have h := diagonalBlocks_on_range P _ hp horth (hsum α) j hx
    exact operator_pow_on_eigenvector (by simpa [v, diagonalCoefficient, hj] using h) r
  · intro α j hj x hx
    have h := operator_pow_on_eigenvector (diagonalBlocks_on_range P _ hp horth (hsum α) j hx) r
    simpa [v, diagonalCoefficient, hj, zero_pow hr.ne'] using h
  · intro a ha B
    simpa only [E, hdim] using block_eigenvalue_growth a ha r hr p hpPos hpLt B

theorem powerQuotients_of_boundedEigenblocks {𝕜 : Type} [RCLike 𝕜]
    (hBound : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
      SectionNineHypotheses 𝕜 X → ∀ n : ℕ, 0 < n → ∀ T ∈ CompactPower 𝕜 X n,
        HasBoundedEigenblocks T (2 / (n : ℝ))) : ScalarPlusNuclear.PowerQuotients 𝕜 := by
  intro X _ _ _ hX r hr
  have hlower := continuum_le_powerQuotientDimension_of_boundedEigenblocks hX hr
    (hBound X hX (r + 1) (by omega))
  refine ⟨compactPower_succ_le hr, closure_compactPower hX hr, hlower, fun hSep => ?_⟩
  have : TopologicalSpace.SeparableSpace X := hSep
  exact le_antisymm (powerQuotientDimension_le_continuum _ _) hlower

theorem powerQuotientsComplex_of_lemma92 (h92 : ScalarPlusNuclear.Lemma92) :
    ScalarPlusNuclear.PowerQuotients ℂ :=
  powerQuotients_of_boundedEigenblocks fun _ _ _ _ hX _ hr _ hT =>
    boundedEigenblocks_of_eigenvaluesInLp (eigenvaluesInLp_of_mem_compactPower h92 hX hr hT)

theorem powerQuotientsReal_of_lemma92 (h92 : ScalarPlusNuclear.Lemma92) :
    ScalarPlusNuclear.PowerQuotients ℝ :=
  powerQuotients_of_boundedEigenblocks fun _ _ _ _ hX _ hr _ hT =>
    boundedEigenblocks_of_realEigenvaluesInLp (realEigenvaluesInLp_of_mem_compactPower h92 hX hr hT)

end ScalarPlusNuclear.Proofs
