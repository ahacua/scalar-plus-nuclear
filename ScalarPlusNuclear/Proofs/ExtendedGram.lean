import ScalarPlusNuclear.Proofs.PietschGram

noncomputable section

open Set Topology

namespace ScalarPlusNuclear.Proofs

variable {E F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The compact Gram hull on the larger space may use a prescribed family of
norm-one extensions of the functionals on the original space. -/
theorem exists_dominating_gram_of_extensions {S : E →L[ℝ] F} {B : ℝ}
    (hB : 0 < B) (hS : PiTwoBound S B) (J : E →L[ℝ] X) (D : Set (Dual ℝ X))
    (hnorm : ∀ g ∈ D, ‖g‖ ≤ 1)
    (hext : ∀ f : Dual ℝ E, ‖f‖ ≤ 1 → ∃ g ∈ D, g.comp J = f) :
    ∃ q ∈ closure (convexHull ℝ (dualGram '' D)),
      ∀ x, ‖S x‖ ^ 2 ≤ B ^ 2 * q (J x, J x) := by
  let K := closure (convexHull ℝ (dualGram '' D))
  let R : PietschPairing X →ₗ[ℝ] PietschPairing E :=
    LinearMap.pi fun p => LinearMap.proj (J p.1, J p.2)
  have hR : Continuous R := continuous_pi fun _ => continuous_apply _
  have hDK : K ⊆ pietschGramHull X := by
    refine closure_mono (convexHull_mono ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨g, mem_closedBall_zero_iff.mpr (hnorm g hg), rfl⟩
  have hK : IsCompact K := isCompact_pietschGramHull.of_isClosed_subset isClosed_closure hDK
  have hsub : pietschGramHull E ⊆ R '' K := by
    refine pietschGramHull_subset _ ((convex_convexHull ℝ _).closure.linear_image R)
      (hK.image hR).isClosed ?_
    intro f hf
    obtain ⟨g, hg, heq⟩ := hext f hf
    refine ⟨dualGram g, subset_closure (subset_convexHull ℝ _ ⟨g, hg, rfl⟩), ?_⟩
    rw [← heq]
    rfl
  obtain ⟨u, hu, hdom⟩ := exists_dominating_gram hB hS
  obtain ⟨q, hq, rfl⟩ := hsub hu
  exact ⟨q, hq, hdom⟩

end ScalarPlusNuclear.Proofs
