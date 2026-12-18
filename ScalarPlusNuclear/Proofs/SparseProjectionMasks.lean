import ScalarPlusNuclear.Proofs.MatrixMixedNorms
import ScalarPlusNuclear.Proofs.SparseProjectionDeletion

noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {n m : ℕ}

private def coordinateSubmodule (s : Finset (Fin n)) : Submodule ℝ (Hilb ℝ n) where
  carrier := {x | ∀ i ∉ s, x i = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := fun i hi => by change x i + y i = 0; rw [hx i hi, hy i hi, add_zero]
  smul_mem' a x hx := fun i hi => by change a * x i = 0; rw [hx i hi, mul_zero]

private theorem maskedSubmodule_le_coordinateSubmodule (s : Finset (Fin n))
    (V : Submodule ℝ (Hilb ℝ n)) : maskedSubmodule s V ≤ coordinateSubmodule s := by
  rintro x ⟨y, _, rfl⟩ i hi
  simp [hi]

private theorem coordinateSubmodule_orthogonal_apply_eq_zero (s : Finset (Fin n))
    {x : Hilb ℝ n} (hx : x ∈ (coordinateSubmodule s)ᗮ) {i : Fin n} (hi : i ∈ s) : x i = 0 := by
  have hunit : unitVec ℝ i ∈ coordinateSubmodule s := by
    intro k hk
    have hki : k ≠ i := fun eq => hk (by simpa [eq] using hi)
    simp [unitVec, hki]
  have h := (Submodule.mem_orthogonal _ _).mp hx _ hunit
  simpa [unitVec, EuclideanSpace.inner_single_left] using h

private theorem euclideanMask_inner_of_supported (s : Finset (Fin n))
    (v x : Hilb ℝ n) (hx : x ∈ coordinateSubmodule s) :
    ⟪euclideanMask s v, x⟫_ℝ = ⟪v, x⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [hi, hx i]

private theorem maskedSubmodule_orthogonal_inf (s : Finset (Fin n))
    (V : Submodule ℝ (Hilb ℝ n)) :
    (maskedSubmodule s V)ᗮ ⊓ coordinateSubmodule s = Vᗮ ⊓ coordinateSubmodule s := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_orthogonal]
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨fun v hv => (euclideanMask_inner_of_supported s v x hx).symm.trans
      (h (euclideanMask s v) (Submodule.mem_map_of_mem hv)), hx⟩
  · rintro ⟨h, hx⟩
    refine ⟨?_, hx⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (euclideanMask_inner_of_supported s v x hx).trans (h v hv)

private theorem starProjection_maskedSubmodule_orthogonal (s : Finset (Fin n))
    (V : Submodule ℝ (Hilb ℝ n)) {x : Hilb ℝ n} (hx : x ∈ coordinateSubmodule s) :
    (maskedSubmodule s V)ᗮ.starProjection x = (Vᗮ ⊓ coordinateSubmodule s).starProjection x := by
  let U := maskedSubmodule s V
  have heq := maskedSubmodule_orthogonal_inf s V
  have hy : Uᗮ.starProjection x ∈ coordinateSubmodule s := by
    have he : Uᗮ.starProjection x = x - U.starProjection x := by
      rw [Submodule.starProjection_orthogonal_val]
    rw [he]
    exact (coordinateSubmodule s).sub_mem hx
      (maskedSubmodule_le_coordinateSubmodule s V (Submodule.starProjection_apply_mem _ _))
  have hmem : Uᗮ.starProjection x ∈ Uᗮ ⊓ coordinateSubmodule s :=
    ⟨Submodule.starProjection_apply_mem _ _, hy⟩
  have hle : Vᗮ ⊓ coordinateSubmodule s ≤ Uᗮ := by
    change Vᗮ ⊓ coordinateSubmodule s ≤ (maskedSubmodule s V)ᗮ
    rw [← heq]
    exact inf_le_left
  refine ((Vᗮ ⊓ coordinateSubmodule s).eq_starProjection_of_mem_orthogonal ?_ ?_).symm
  · change Uᗮ.starProjection x ∈ Vᗮ ⊓ coordinateSubmodule s
    rw [← heq]
    exact hmem
  · exact Submodule.orthogonal_le hle (Uᗮ.sub_starProjection_mem_orthogonal x)

private theorem card_compl_le_of_retained (s : Finset (Fin n)) {β : ℝ}
    (hs : (1 - β) * (n : ℝ) ≤ (s.card : ℝ)) : ((sᶜ).card : ℝ) ≤ β * n := by
  have h : ((sᶜ).card : ℝ) + (s.card : ℝ) = n := by
    exact_mod_cast (by simpa [Finset.card_compl] using
      Nat.sub_add_cancel (Finset.card_le_univ s) : (sᶜ).card + s.card = n)
  linarith

theorem euclideanKashin_maskedSubmodule (t : Finset (Fin m))
    (W : Submodule ℝ (Hilb ℝ m)) {c : ℝ} (hc : 0 ≤ c) (hW : EuclideanKashin c W)
    (ht : Real.sqrt (((tᶜ).card : ℝ) / m) ≤ c / 2) :
    EuclideanKashin (c / 2) (maskedSubmodule t W) := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ c / 2)).trans
    (kashin_restrictCoordinates t x.ofLp (hW x hx) ht)
  rw [sqrt_meanPair_euclidean, sqrt_meanPair_euclidean]
  exact div_le_div_of_nonneg_right
    (by simpa using (euclideanMask t).le_of_opNorm_le (euclideanMask_norm_le t) x)
      (Real.sqrt_nonneg _)

private theorem sparse_vector_starProjection_lower (s : Finset (Fin m)) (z : Hilb ℝ m)
    (W : Submodule ℝ (Hilb ℝ m)) {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (hW : EuclideanKashin (c / 2) W) (hz : ∀ i, z i ≠ 0 → i ∈ s)
    (hs : Real.sqrt ((s.card : ℝ) / m) ≤ c / 4) : (c / 8) * ‖z‖ ≤ ‖Wᗮ.starProjection z‖ := by
  let w := W.starProjection z
  have hz' : restrictCoordinates s z.ofLp = z.ofLp := by
    funext i
    by_cases hp : i ∈ s
    · simp [restrictCoordinates, hp]
    · simp [restrictCoordinates, hp, show z.ofLp i = 0 from not_not.mp (mt (hz i) hp)]
  have h := kashin_sparse_residual s z.ofLp w.ofLp hc hc₁ hz'
    (hW w (Submodule.starProjection_apply_mem _ _)) hs
  change (c / 8) * Real.sqrt (meanPair z.ofLp z.ofLp) ≤
    Real.sqrt (meanPair (z - w).ofLp (z - w).ofLp) at h
  rw [sqrt_meanPair_euclidean, sqrt_meanPair_euclidean, ← mul_div_assoc] at h
  rw [Submodule.starProjection_orthogonal_val]
  by_cases hm : m = 0
  · subst m
    have hz0 : z = 0 := Subsingleton.elim _ _
    simp [hz0]
  · exact (div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr (by positivity : 0 < (m : ℝ)))).mp h

theorem matrix_sparse_rows_projection_lower
    (t : Finset (Fin m)) (W : Submodule ℝ (Hilb ℝ m)) (A : EuclideanMatrix n m)
    {c δ : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) (hδ₀ : 0 ≤ δ) (hW : EuclideanKashin c W)
    (ht : Real.sqrt (((tᶜ).card : ℝ) / m) ≤ c / 2) (hδ : Real.sqrt δ ≤ c / 4)
    (hA : ∀ i j, A (i, j) ≠ 0 → j ∈ t)
    (hrow : ∀ i, ((t.filter fun j => A (i, j) ≠ 0).card : ℝ) ≤ δ * t.card) :
    (c / 8) * ‖A‖ ≤ ‖matrixOnRows (maskedSubmodule t W)ᗮ.starProjection A‖ := by
  classical
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow, euclideanMatrix_norm_sq_rows A, Finset.mul_sum, euclideanMatrix_norm_sq_rows]
  apply Finset.sum_le_sum
  intro i _
  rw [euclideanRow_matrixOnRows, ← mul_pow]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr
  let u := t.filter fun j => A (i, j) ≠ 0
  have htcard : (t.card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (show t.card ≤ m by simpa using Finset.card_le_univ t)
  have hu : (u.card : ℝ) ≤ δ * m :=
    (hrow i).trans (mul_le_mul_of_nonneg_left htcard hδ₀)
  have huδ : (u.card : ℝ) / m ≤ δ := by
    by_cases hm : m = 0
    · simpa [hm] using hδ₀
    · exact (div_le_iff₀ (by positivity : 0 < (m : ℝ))).mpr hu
  apply sparse_vector_starProjection_lower u _ _ hc hc₁
    (euclideanKashin_maskedSubmodule t W hc hW ht) _ ((Real.sqrt_le_sqrt huδ).trans hδ)
  intro j hj
  exact Finset.mem_filter.mpr ⟨hA i j hj, hj⟩

/-- The sparse upper projection estimate with a fixed right projection. -/
def SparseColumnProjectionUpper (V : Submodule ℝ (Hilb ℝ n))
    (Q : Submodule ℝ (Hilb ℝ m)) (δ α ξ : ℝ) : Prop :=
  ∀ A : EuclideanMatrix n m, (∀ j, ((Finset.univ.filter fun i => A (i, j) ≠ 0).card : ℝ) ≤ δ * n) →
    ‖matrixOnColumns V.starProjection (matrixOnRows Q.starProjection A)‖ ^ 2 ≤
      α * ‖matrixOnRows Q.starProjection A‖ ^ 2 + ξ * ‖A‖ ^ 2

/-- The full-space sparse upper estimate implies the deletion-uniform lower bound.
The added coordinates in the lifting argument increase each column support by
at most the number of deleted rows. -/
theorem deletionSparseLower_of_sparseColumnProjectionUpper
    (hm : 0 < m) (V : Submodule ℝ (Hilb ℝ n)) (W : Submodule ℝ (Hilb ℝ m))
    {c β δ γ α ξ σ : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (hδ₀ : 0 ≤ δ)
    (hβ : Real.sqrt β ≤ c / 2) (hδ : Real.sqrt δ ≤ c / 4) (hσ : δ + β ≤ σ)
    (hα : α ≤ 1) (hξ : ξ ≤ 1 - α) (hγ₀ : 0 ≤ γ)
    (hγ : γ ^ 2 ≤ (1 - α) * (c / 8) ^ 2 - ξ) (hW : EuclideanKashin c W)
    (hupper : ∀ t : Finset (Fin m), (1 - β) * (m : ℝ) ≤ (t.card : ℝ) →
      SparseColumnProjectionUpper V (maskedSubmodule t W)ᗮ σ α ξ) :
    DeletionSparseLower V W β δ γ := by
  classical
  intro s t hs ht A hA hrow hcol
  let S := coordinateSubmodule s
  let Q := (maskedSubmodule t W)ᗮ
  have hAs (j : Fin m) : euclideanColumn A j ∈ S := by
    intro i hi
    exact not_not.mp fun hz => hi (hA i j hz).1
  have htβ : ((tᶜ).card : ℝ) / m ≤ β :=
    (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr (card_compl_le_of_retained t ht)
  have hrowLower := matrix_sparse_rows_projection_lower t W A hc.le hc₁ hδ₀ hW
    ((Real.sqrt_le_sqrt htβ).trans hβ) hδ (fun i j hij => (hA i j hij).2) hrow
  have hsupper (B : EuclideanMatrix n m) (hB : ∀ j, euclideanColumn B j ∈ Sᗮ) :
      ‖matrixOnColumns V.starProjection (matrixOnRows Q.starProjection (A + B))‖ ^ 2 ≤
        α * ‖matrixOnRows Q.starProjection (A + B)‖ ^ 2 + ξ * ‖A + B‖ ^ 2 := by
    apply hupper t ht
    intro j
    let R := s.filter fun i => A (i, j) ≠ 0
    have hsub : (Finset.univ.filter fun i => (A + B) (i, j) ≠ 0) ⊆ R ∪ sᶜ := by
      intro i hi
      rw [Finset.mem_union]
      by_cases his : i ∈ s
      · left
        have hb : B (i, j) = 0 := coordinateSubmodule_orthogonal_apply_eq_zero s (hB j) his
        have hne := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨his, by simpa [hb] using hne⟩
      · exact Or.inr (by simpa using his)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    calc
      _ ≤ (R.card : ℝ) + ((sᶜ).card : ℝ) := by exact_mod_cast hcard
      _ ≤ δ * (s.card : ℝ) + β * n := add_le_add (hcol j) (card_compl_le_of_retained s hs)
      _ ≤ (δ + β) * n := by
        rw [add_mul]
        have hsle : (s.card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show s.card ≤ n by simpa using Finset.card_le_univ s)
        exact add_le_add (mul_le_mul_of_nonneg_left hsle hδ₀) le_rfl
      _ ≤ σ * n := mul_le_mul_of_nonneg_right hσ (Nat.cast_nonneg n)
  have hlower := sparseProjection_deletion_sq_lower V S Q A hAs hξ hsupper
  have hproj : matrixOnColumns (Vᗮ ⊓ S).starProjection (matrixOnRows Q.starProjection A) =
      doubleOrthogonalResidual s t V W A := by
    ext ⟨i,j⟩
    have hsup : euclideanColumn (matrixOnRows Q.starProjection A) j ∈ S := by
      rw [euclideanColumn_matrixOnRows]
      exact S.sum_mem fun k _ => S.smul_mem _ (hAs k)
    exact congrArg (fun x : Hilb ℝ n => x i)
      (starProjection_maskedSubmodule_orthogonal s V hsup).symm
  rw [hproj] at hlower
  apply (sq_le_sq₀ (mul_nonneg hγ₀ (norm_nonneg _)) (norm_nonneg _)).mp
  calc
    _ ≤ ((1 - α) * (c / 8) ^ 2 - ξ) * ‖A‖ ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hγ (sq_nonneg _)
    _ ≤ (1 - α) * ‖matrixOnRows Q.starProjection A‖ ^ 2 - ξ * ‖A‖ ^ 2 := by
      rw [sub_mul, mul_assoc, ← mul_pow]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hrowLower) (sub_nonneg.mpr hα)) _
    _ ≤ _ := hlower

end ScalarPlusNuclear.Proofs
