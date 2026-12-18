import ScalarPlusNuclear.Proofs.Cotype
import ScalarPlusNuclear.Proofs.NuclearHilbertLimit
import ScalarPlusNuclear.Proofs.Pietsch
import ScalarPlusNuclear.Proofs.Schur
import ScalarPlusNuclear.Proofs.TraceEstimate

noncomputable section

namespace ScalarPlusNuclear.Proofs

/-- The finite-dimensional Hilbert-factor estimate used in the manuscript's
proof of Proposition 7.3. The left side is the frozen nuclear norm bound. -/
def FinitePisierEstimate : Prop :=
  ∀ (E Y : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
    HasCotypeTwo ℝ E → HasCotypeTwo ℝ (Dual ℝ Y) →
    ∃ C : ℝ, 0 < C ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [CompleteSpace H] [FiniteDimensional ℝ H]
        (U : E →L[ℝ] H) (V : H →L[ℝ] Y) (b d : ℝ),
        PiTwoBound U b → PiTwoBound (realAdjoint V) d → NuclearBound (V.comp U) (C * b * d)

/-- The finite Pisier estimate suffices for Proposition 7.3 once Pietsch
factorization, the Schur property, and the two cotype estimates are available. -/
theorem proposition73_of_finite_pisier (hPisier : FinitePisierEstimate) :
    ScalarPlusNuclear.Proposition73 := by
  intro r Y _ _ _ c E _ _ _ hE
  have hSchur := lemma31 r Y c
  have hY := (lemma71 r Y c).2
  obtain ⟨C₀, hC₀, hFin⟩ := hPisier E Y hE hY
  have hK : 0 < c.K := by
    unfold Construction.K ACRun.B
    have hM := r.M_ge
    have hκ := r.κ_pos
    have hη := c.η_pos
    positivity
  let C := C₀ * (90 * c.K)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun S b hS => ?_⟩
  have hb : 0 ≤ b := hS.1
  have hbump (δ : ℝ) (hδ : 0 < δ) : NuclearBound S (C * (b + δ)) := by
    have hSδ : PiTwoBound S (b + δ) :=
      ⟨by positivity, fun d L hL => (hS.2 d L hL).trans (le_add_of_nonneg_right hδ.le)⟩
    obtain ⟨H, A, V, hA, hV, hS'⟩ := real_pietsch_factorization S (by positivity) hSδ
    have hFdata (W : Submodule ℝ H.carrier) [FiniteDimensional ℝ W]
        (U : E →L[ℝ] W) (Z : W →L[ℝ] Y) (hU : PiTwoBound U (b + δ)) :
        NuclearBound (Z.comp U) (C * (b + δ) * ‖Z‖) := by
      have : CompleteSpace W := FiniteDimensional.complete ℝ W
      have hZ := (lemma72 r Y c).2 W Z
      have h := hFin W U Z (b + δ) (90 * c.K * ‖Z‖) hU hZ
      convert h using 1
      dsimp [C]
      ring
    have hB := nuclearBound_of_finite_hilbert_estimates hSchur V A hC.le hA hFdata
    rw [hS'] at hB
    exact nuclearBound_mono hB (mul_le_of_le_one_right (by positivity) hV)
  have hBound : NuclearBound S (C * b) := by
    refine ⟨by positivity, fun ε hε => ?_⟩
    let δ := (ε / 2) / C
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨f, y, hrep, hcost⟩ := (hbump δ hδ).2 (ε / 2) (by positivity)
    have hmul : C * δ = ε / 2 := by
      dsimp [δ]
      rw [mul_comm, div_mul_cancel₀ _ hC.ne']
    refine ⟨f, y, hrep, ?_⟩
    rw [mul_add, hmul] at hcost
    linarith
  exact ⟨isNuclear_of_nuclearBound hBound, hBound⟩

end ScalarPlusNuclear.Proofs
