import ScalarPlusNuclear.Proofs.HaarACBlock
import ScalarPlusNuclear.Proofs.HaarSparseProjectionProbability
import ScalarPlusNuclear.Proofs.NumberedReduction

namespace ScalarPlusNuclear.Proofs

theorem lemma21 : ScalarPlusNuclear.Lemma21 :=
  lemma21_of_haar_gram (exists_orthogonalHaar_sparseGram_probability
    (show 0 < (gaussianKashinConstant / 8) ^ 2 / 6 by
      have := gaussianKashinConstant_pos
      positivity))

theorem branchConstructions : ScalarPlusNuclear.BranchConstructions :=
  branchConstructions_of_lemma21 lemma21

theorem numberedStatements : ScalarPlusNuclear.NumberedStatements :=
  numberedStatements_of_lemma21 lemma21

theorem theorem11Real : ScalarPlusNuclear.Theorem11 ℝ :=
  numberedStatements.1.1.1

theorem theorem11Complex : ScalarPlusNuclear.Theorem11 ℂ :=
  numberedStatements.1.1.2

theorem theorem12Real : ScalarPlusNuclear.Theorem12 ℝ :=
  numberedStatements.1.2.1

theorem theorem12Complex : ScalarPlusNuclear.Theorem12 ℂ :=
  numberedStatements.1.2.2

end ScalarPlusNuclear.Proofs
