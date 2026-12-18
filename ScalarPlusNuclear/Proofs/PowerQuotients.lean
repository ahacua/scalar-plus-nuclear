import ScalarPlusNuclear.Proofs.PowerQuotientLower
import ScalarPlusNuclear.Proofs.SharpPowers
import ScalarPlusNuclear.Proofs.SpectralSummability

namespace ScalarPlusNuclear.Proofs

theorem theorem93 : ScalarPlusNuclear.Theorem93 :=
  ⟨⟨powerQuotientsReal_of_lemma92 lemma92, sharpPowersReal⟩,
    ⟨powerQuotientsComplex_of_lemma92 lemma92, sharpPowersComplex⟩⟩

end ScalarPlusNuclear.Proofs
