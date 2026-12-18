import ScalarPlusNuclear
import ScalarPlusNuclear.Proofs.AdaptiveBlocks
import ScalarPlusNuclear.Proofs.BranchCharts
import ScalarPlusNuclear.Proofs.BranchReduction
import ScalarPlusNuclear.Proofs.MainReduction
import ScalarPlusNuclear.Proofs.Proposition73Reduction
import ScalarPlusNuclear.Proofs.SectionNineIdeals
import ScalarPlusNuclear.Proofs.CompactSquare
import ScalarPlusNuclear.Proofs.Commutators
import ScalarPlusNuclear.Proofs.PowerQuotients
import ScalarPlusNuclear.Proofs.PisierFinite

namespace ScalarPlusNuclear.Proofs

theorem betweenBranches_of_finite_pisier (hP : FinitePisierEstimate) :
    ScalarPlusNuclear.BetweenBranches :=
  betweenBranches_of_estimates lemma51 lemma71 (proposition73_of_finite_pisier hP)

theorem betweenBranches : ScalarPlusNuclear.BetweenBranches :=
  betweenBranches_of_estimates lemma51 lemma71 proposition73

theorem mainResults_of_branches_and_pisier (hbranches : ScalarPlusNuclear.BranchConstructions)
    (hP : FinitePisierEstimate) :
    ScalarPlusNuclear.MainResults := by
  have hR := theorem12Real_of_constructions hbranches (betweenBranches_of_finite_pisier hP)
    lemma31 proposition62 lemma71 (proposition73_of_finite_pisier hP)
  have hC := theorem12Complex_of_real hR
  exact ⟨⟨theorem11_of_theorem12 hR, theorem11_of_theorem12 hC⟩, hR, hC⟩

theorem numberedStatements_of_dependencies (h21 : ScalarPlusNuclear.Lemma21)
    (hbranches : ScalarPlusNuclear.BranchConstructions) (hP : FinitePisierEstimate) :
    ScalarPlusNuclear.NumberedStatements :=
  ⟨mainResults_of_branches_and_pisier hbranches hP,
    ⟨h21, lemma31, lemma41, lemma51, corollary52, lemma61, proposition62, lemma71, lemma72,
      proposition73_of_finite_pisier hP⟩,
    ⟨⟨proposition91Real, corollary94Real, proposition95Real⟩,
      ⟨proposition91Complex, corollary94Complex, proposition95Complex⟩, lemma92, theorem93⟩⟩

/-- The two finite-dimensional analytic premises suffice for the full numbered conjunction. -/
theorem numberedStatements_of_finite_inputs
    (hBlocks : ∃ κ M : ℝ, 0 < κ ∧ 1 ≤ M ∧ OneBlockExistence κ M)
    (hPisier : FinitePisierDecomposition) : ScalarPlusNuclear.NumberedStatements := by
  obtain ⟨κ, M, hκ, hM, hBlock⟩ := hBlocks
  have h21 := lemma21_of_oneBlockExistence hκ hM hBlock
  exact numberedStatements_of_dependencies h21 (branchConstructions_of_lemma21 h21)
    (finitePisierEstimate_of_decomposition hPisier)

theorem numberedStatements_of_blocks_and_tables
    (hBlocks : ∃ κ M : ℝ, 0 < κ ∧ 1 ≤ M ∧ OneBlockExistence κ M)
    (hTables : FinitePisierWalshTableExistence) : ScalarPlusNuclear.NumberedStatements :=
  numberedStatements_of_finite_inputs hBlocks (finitePisierDecomposition_of_walshTables hTables)

theorem mainResults_of_scheduled_run (r : ACRun)
    (hdim : ∀ (α : Branch) (n i k : ℕ), Scheduled n i k →
      r.dim (treeQuotientIndex α n i k) = stageListDimension i k) : ScalarPlusNuclear.MainResults :=
  mainResults_of_branches_and_pisier (branchConstructions_of_run r hdim)
    (finitePisierEstimate_of_decomposition (finitePisierDecomposition_of_walshTables finitePisierWalshTableExistence))

theorem numberedStatements_of_lemma21 (h21 : ScalarPlusNuclear.Lemma21) :
    ScalarPlusNuclear.NumberedStatements :=
  numberedStatements_of_dependencies h21 (branchConstructions_of_lemma21 h21)
    (finitePisierEstimate_of_decomposition (finitePisierDecomposition_of_walshTables finitePisierWalshTableExistence))

end ScalarPlusNuclear.Proofs
