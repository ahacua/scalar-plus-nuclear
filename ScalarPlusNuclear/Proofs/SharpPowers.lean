import ScalarPlusNuclear.Proofs.DiagonalBlocks
import ScalarPlusNuclear.Proofs.DisjointProjections
import ScalarPlusNuclear.Proofs.EigenblockBounds
import ScalarPlusNuclear.Proofs.CompactGeneralizedEigenspaces
import ScalarPlusNuclear.Proofs.ComplexificationSpectrum

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

theorem exists_compact_sharp_blocks (hX : ¬ FiniteDimensional 𝕜 X) :
    ∃ S : Operators 𝕜 X, IsCompactOperator S ∧ ∀ r : ℕ, 0 < r → ∀ p : ℝ, 0 < p →
      p < 2 / (r : ℝ) → ¬ HasBoundedEigenblocks (S ^ r) p := by
  obtain ⟨P, hI, hfin, hdim, horth, hnorm⟩ := exists_disjoint_projections hX blockRank blockRank_pos
  let S := diagonalBlocks P Set.univ
  have hsum := summable_diagonalBlocks P Set.univ (by norm_num : (0 : ℝ) ≤ 12) hnorm
  refine ⟨S, isCompactOperator_diagonalBlocks P Set.univ hfin hsum, ?_⟩
  intro r hr p hp hpr
  rintro ⟨B, hB⟩
  obtain ⟨N, hN⟩ := block_eigenvalue_growth 1 zero_lt_one r hr p hp hpr B
  let z₀ := (blockWeight N : 𝕜) ^ r
  have hnonzero : z₀ ≠ 0 := pow_ne_zero _ (RCLike.ofReal_ne_zero.mpr (blockWeight_pos N).ne')
  have heig (x : X) (hx : x ∈ LinearMap.range (P N).toLinearMap) :
      (S ^ r) x = z₀ • x := by
    apply operator_pow_on_eigenvector
    simpa [S, diagonalCoefficient] using diagonalBlocks_on_range P Set.univ hI horth hsum N hx
  have hcon := hB z₀ hnonzero _ (hfin N) heig
  rw [hdim] at hcon
  simp only [z₀, norm_pow, RCLike.norm_ofReal, abs_of_pos (blockWeight_pos N)] at hcon
  exact (not_le_of_gt (by simpa only [one_mul] using hN N le_rfl)) hcon

omit [CompleteSpace X] in
private theorem isCompactOperator_pow' (T : Operators 𝕜 X) (hT : IsCompactOperator T)
    (r : ℕ) (hr : 0 < r) : IsCompactOperator (T ^ r : Operators 𝕜 X) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [pow_succ']
  exact hT.comp_clm _

theorem sharpPowersComplex : ScalarPlusNuclear.SharpPowersComplex := by
  intro X _ _ _ hX
  obtain ⟨S, hS, hblocks⟩ := exists_compact_sharp_blocks hX.1
  refine ⟨S, hS, fun r hr p hp hpr => ?_⟩
  have hfinite (z : ℂ) (hz : z ≠ 0) :
      FiniteDimensional ℂ (Module.End.maxGenEigenspace (S ^ r).toLinearMap z) :=
    finiteDimensional_maxGenEigenspace_of_compact (isCompactOperator_pow' S hS r hr) hz
  intro hs
  exact hblocks r hr p hp hpr (boundedEigenblocks_of_eigenvaluesInLp ⟨hfinite, hs.2⟩)

theorem sharpPowersReal : ScalarPlusNuclear.SharpPowersReal := by
  intro X _ _ _ hX
  obtain ⟨S, hS, hblocks⟩ := exists_compact_sharp_blocks hX.1
  refine ⟨S, hS, fun r hr p hp hpr => ?_⟩
  let E : Space ℝ := { carrier := X }
  obtain ⟨Z, ⟨a⟩⟩ := existsComplexification E
  let T := (S ^ r : Operators ℝ X)
  let U := complexifyOperator a T
  have hcompact : IsCompactOperator U :=
    isNuclear_isCompactOperator (isNuclear_complexifyOperator a
      (isCompactOperator_isNuclear hX (isCompactOperator_pow' S hS r hr)))
  have he := complexTensorEquiv_intertwines a a T U (complexifyOperator_j a T)
  have hfinite (z : ℂ) (hz : z ≠ 0) :
      FiniteDimensional ℂ (Module.End.maxGenEigenspace (T.toLinearMap.baseChange ℂ) z) := by
    let _ := finiteDimensional_maxGenEigenspace_of_compact hcompact hz
    let F := Module.End.maxGenEigenspace (T.toLinearMap.baseChange ℂ) z
    let I := ((complexTensorEquiv a).toLinearMap.comp F.subtype).codRestrict
      (Module.End.maxGenEigenspace U.toLinearMap z)
      (fun x => Module.End.mapsTo_genEigenspace_of_comp _ he z ⊤ x.property)
    apply FiniteDimensional.of_injective I
    intro x y h
    have hh : (I x).val = (I y).val := congrArg Subtype.val h
    change complexTensorEquiv a x.val = complexTensorEquiv a y.val at hh
    exact Subtype.ext ((complexTensorEquiv a).injective hh)
  intro hs
  exact hblocks r hr p hp hpr (boundedEigenblocks_of_realEigenvaluesInLp ⟨hfinite, hs.2⟩)

end ScalarPlusNuclear.Proofs
