import ScalarPlusNuclear.Proofs.CotypeBounds
import ScalarPlusNuclear.Proofs.GaussianCotypeTwo

noncomputable section

namespace ScalarPlusNuclear.Proofs

theorem lemma71 : ScalarPlusNuclear.Lemma71 := by
  intro r X _ _ _ c
  have hB : 0 ≤ r.B := by
    unfold ACRun.B
    exact div_nonneg (by linarith [r.M_ge]) r.κ_pos.le
  exact ⟨hasCotypeTwo_of_gaussian hB (fun _ x => gaussian_primal_bound c x),
    hasCotypeTwo_of_gaussian (inv_nonneg.mpr c.η_pos.le) (fun _ f => gaussian_dual_bound c f)⟩

end ScalarPlusNuclear.Proofs
