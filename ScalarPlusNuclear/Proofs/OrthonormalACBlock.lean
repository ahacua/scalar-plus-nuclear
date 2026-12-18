import ScalarPlusNuclear.Proofs.AdaptiveBlocks
import ScalarPlusNuclear.Proofs.Blocks
import ScalarPlusNuclear.Proofs.OrthogonalSynthesis

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal
namespace ScalarPlusNuclear.Proofs

variable {ι : Type} [Fintype ι] {N d : ℕ}

def hilbertCoordinates (N : ℕ) : Hilb ℝ N ≃ₗ[ℝ] Coordinates N :=
  WithLp.linearEquiv 2 ℝ (Coordinates N)

theorem meanPair_hilbertCoordinates (x y : Hilb ℝ N) :
    meanPair (hilbertCoordinates N x) (hilbertCoordinates N y) =
      ⟪x, y⟫_ℝ / (N : ℝ) := by
  rw [PiLp.inner_apply]
  simp [meanPair, hilbertCoordinates, RCLike.inner_apply, mul_comm]

theorem sqrt_meanPair_hilbertCoordinates (x : Hilb ℝ N) :
    Real.sqrt (meanPair (hilbertCoordinates N x) (hilbertCoordinates N x)) =
      ‖x‖ / Real.sqrt (N : ℝ) := by
  rw [meanPair_hilbertCoordinates, real_inner_self_eq_norm_sq, Real.sqrt_div (sq_nonneg ‖x‖),
    Real.sqrt_sq (norm_nonneg x)]

theorem meanL1_hilbertCoordinates (x : Hilb ℝ N) :
    meanL1 (hilbertCoordinates N x) = (∑ i, |x i|) / (N : ℝ) := rfl

theorem kashin_hilbertCoordinates_iff (U : Submodule ℝ (Hilb ℝ N)) (κ : ℝ) :
    (∀ z ∈ U.map (hilbertCoordinates N).toLinearMap,
      κ * Real.sqrt (meanPair z z) ≤ meanL1 z) ↔
      ∀ x ∈ U, κ * (‖x‖ / Real.sqrt (N : ℝ)) ≤ (∑ i, |x i|) / (N : ℝ) := by
  constructor
  · intro h x hx
    have h' := h (hilbertCoordinates N x) (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
    simpa only [sqrt_meanPair_hilbertCoordinates, meanL1_hilbertCoordinates] using h'
  · rintro h _ ⟨x, hx, rfl⟩
    change κ * Real.sqrt (meanPair (hilbertCoordinates N x) (hilbertCoordinates N x)) ≤
      meanL1 (hilbertCoordinates N x)
    rw [sqrt_meanPair_hilbertCoordinates, meanL1_hilbertCoordinates]
    exact h x hx

def orthoBasisPart (b : OrthonormalBasis ι ℝ (Hilb ℝ N)) (s : Set ι) :
    Submodule ℝ (Hilb ℝ N) :=
  Submodule.span ℝ (b '' s)

private theorem orthoBasisPart_isOrtho (b : OrthonormalBasis ι ℝ (Hilb ℝ N))
    {s t : Set ι} (h : Disjoint s t) : Submodule.IsOrtho (orthoBasisPart b s) (orthoBasisPart b t) := by
  apply Submodule.isOrtho_span.mpr
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  apply b.orthonormal.inner_eq_zero
  intro hij
  subst j
  exact Set.disjoint_left.mp h hi hj

private theorem orthoBasisPart_cover (b : OrthonormalBasis ι ℝ (Hilb ℝ N))
    {s t q : Set ι} (h : ∀ i, i ∈ s ∨ i ∈ t ∨ i ∈ q) :
    orthoBasisPart b s ⊔ orthoBasisPart b t ⊔ orthoBasisPart b q = ⊤ := by
  apply top_unique
  rw [← b.toBasis.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  rcases h i with hi | hi | hi
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨i, hi, rfl⟩))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨i, hi, rfl⟩))
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, hi, rfl⟩)

private theorem meanOrthogonal_map_hilbertCoordinates {U V : Submodule ℝ (Hilb ℝ N)}
    (h : Submodule.IsOrtho U V) :
    ACBlock.orthogonal (U.map (hilbertCoordinates N).toLinearMap)
      (V.map (hilbertCoordinates N).toLinearMap) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  change meanPair (hilbertCoordinates N x) (hilbertCoordinates N y) = 0
  rw [meanPair_hilbertCoordinates, h.inner_eq hx hy, zero_div]

private theorem orthogonalSynthesis_unitVec (v : Fin d → Hilb ℝ N) (i : Fin d) :
    orthogonalSynthesis v (unitVec ℝ i) = v i := by
  classical
  rw [orthogonalSynthesis_apply, Finset.sum_eq_single i]
  · simp [unitVec]
  · intro j _ hij
    simp [unitVec, EuclideanSpace.single, hij]
  · simp

private theorem orthogonalSynthesis_range (v : Fin d → Hilb ℝ N) :
    LinearMap.range (orthogonalSynthesis v).toLinearMap = Submodule.span ℝ (Set.range v) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change orthogonalSynthesis v x ∈ _
    rw [orthogonalSynthesis_apply]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨unitVec ℝ i, orthogonalSynthesis_unitVec v i⟩

def orthonormalFrameMap (v : Fin d → Hilb ℝ N) (hv : Orthonormal ℝ v) :
    Hilb ℝ d →ₗᵢ[ℝ] Hilb ℝ N where
  toLinearMap := (orthogonalSynthesis v).toLinearMap
  norm_map' x := by
    change ‖orthogonalSynthesis v x‖ = ‖x‖
    have hs : ‖orthogonalSynthesis v x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [orthogonalSynthesis_norm_sq _ (fun _ _ hij => hv.inner_eq_zero hij),
        EuclideanSpace.real_norm_sq_eq]
      simp [hv.norm_eq_one]
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hs

theorem orthonormalFrameMap_range (v : Fin d → Hilb ℝ N) (hv : Orthonormal ℝ v) :
    LinearMap.range (orthonormalFrameMap v hv).toLinearMap = Submodule.span ℝ (Set.range v) :=
  orthogonalSynthesis_range v

def middleBasisFrame (b : OrthonormalBasis ι ℝ (Hilb ℝ N)) (e : Fin d ↪ ι) :
    Hilb ℝ d →ₗᵢ[ℝ] Hilb ℝ N :=
  orthonormalFrameMap (b ∘ e) (b.orthonormal.comp e e.injective)

theorem middleBasisFrame_range (b : OrthonormalBasis ι ℝ (Hilb ℝ N)) (e : Fin d ↪ ι) :
    LinearMap.range (middleBasisFrame b e).toLinearMap = orthoBasisPart b (Set.range e) := by
  change LinearMap.range (orthogonalSynthesis (b ∘ e)).toLinearMap = _
  rw [orthogonalSynthesis_range, Set.range_comp]
  rfl

/-- Two Hilbert isometries onto the same range differ by a surjective isometry
of their common domain. -/
theorem exists_rightIsometry_of_range_eq (f g : Hilb ℝ d →ₗᵢ[ℝ] Hilb ℝ N)
    (h : LinearMap.range f.toLinearMap = LinearMap.range g.toLinearMap) :
    ∃ u : Hilb ℝ d ≃ₗᵢ[ℝ] Hilb ℝ d, ∀ x, g (u x) = f x := by
  let e := LinearIsometryEquiv.ofEq _ _ h
  refine ⟨f.equivRange.trans (e.trans g.equivRange.symm), fun x => ?_⟩
  change g (g.equivRange.symm (e (f.equivRange x))) = f x
  rw [← LinearIsometry.equivRange_apply_coe g, LinearIsometryEquiv.apply_symm_apply]
  exact LinearIsometryEquiv.coe_ofEq_apply h (f.equivRange x)

def blockOfOrthonormalBasis (hN : 0 < N) (b : OrthonormalBasis ι ℝ (Hilb ℝ N))
    (s t : Set ι) (e : Fin d ↪ ι) : ACBlock d where
  N := N
  positive := hN
  W := (orthoBasisPart b s).map (hilbertCoordinates N).toLinearMap
  R := (orthoBasisPart b t).map (hilbertCoordinates N).toLinearMap
  I := (hilbertCoordinates N).toLinearMap.comp
    (Real.sqrt (N : ℝ) • (middleBasisFrame b e).toLinearMap)

theorem blockOfOrthonormalBasis_middle (hN : 0 < N) (b : OrthonormalBasis ι ℝ (Hilb ℝ N))
    (s t : Set ι) (e : Fin d ↪ ι) :
    (blockOfOrthonormalBasis hN b s t e).H =
      (orthoBasisPart b (Set.range e)).map (hilbertCoordinates N).toLinearMap := by
  change LinearMap.range ((hilbertCoordinates N).toLinearMap.comp
    (Real.sqrt (N : ℝ) • (middleBasisFrame b e).toLinearMap)) = _
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [LinearMap.range_comp, LinearMap.range_smul _ _ (Real.sqrt_pos.mpr hn).ne',
    middleBasisFrame_range]

theorem blockOfOrthonormalBasis_I_unitVec (hN : 0 < N)
    (b : OrthonormalBasis ι ℝ (Hilb ℝ N)) (s t : Set ι) (e : Fin d ↪ ι) (i : Fin d) :
    (blockOfOrthonormalBasis hN b s t e).I (unitVec ℝ i) =
      Real.sqrt (N : ℝ) • hilbertCoordinates N (b (e i)) := by
  change hilbertCoordinates N (Real.sqrt (N : ℝ) • orthogonalSynthesis (b ∘ e) (unitVec ℝ i)) = _
  rw [orthogonalSynthesis_unitVec, map_smul]
  rfl

/-- The rows of the normalized middle frame are the middle basis entries
multiplied by the square root of the ambient dimension. -/
theorem blockOfOrthonormalBasis_row_apply (hN : 0 < N)
    (b : OrthonormalBasis ι ℝ (Hilb ℝ N)) (s t : Set ι) (e : Fin d ↪ ι)
    (a : Fin N) (i : Fin d) :
    (blockOfOrthonormalBasis hN b s t e).row a i = Real.sqrt (N : ℝ) * b (e i) a := by
  have hrow := inner_row (blockOfOrthonormalBasis hN b s t e) (unitVec ℝ i) a
  rw [blockOfOrthonormalBasis_I_unitVec] at hrow
  simpa [unitVec, EuclideanSpace.inner_single_left, hilbertCoordinates] using hrow

def normalizedFrameRows (v : Fin d → Hilb ℝ N) (a : Fin N) : Hilb ℝ d :=
  WithLp.toLp 2 (fun i => Real.sqrt (N : ℝ) * v i a)

theorem inner_normalizedFrameRows (v : Fin d → Hilb ℝ N) (a : Fin N) (x : Hilb ℝ d) :
    ⟪x, normalizedFrameRows v a⟫_ℝ = Real.sqrt (N : ℝ) * (orthogonalSynthesis v x) a := by
  rw [PiLp.inner_apply, orthogonalSynthesis_apply]
  change (∑ i, ⟪x i, Real.sqrt (N : ℝ) * v i a⟫_ℝ) =
    Real.sqrt (N : ℝ) * (EuclideanSpace.proj a) (∑ i, x i • v i)
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change ⟪x i, Real.sqrt (N : ℝ) * v i a⟫_ℝ = Real.sqrt (N : ℝ) * (x i * v i a)
  simp [RCLike.inner_apply, mul_comm, mul_left_comm]

theorem normalizedFrameRows_changeOfBasis (v w : Fin d → Hilb ℝ N)
    (hv : Orthonormal ℝ v) (hw : Orthonormal ℝ w)
    (h : Submodule.span ℝ (Set.range v) = Submodule.span ℝ (Set.range w)) :
    ∃ u : Hilb ℝ d ≃ₗᵢ[ℝ] Hilb ℝ d,
      ∀ a, normalizedFrameRows v a = u.symm (normalizedFrameRows w a) := by
  have hr : LinearMap.range (orthonormalFrameMap v hv).toLinearMap =
      LinearMap.range (orthonormalFrameMap w hw).toLinearMap := by
    simpa only [orthonormalFrameMap_range] using h
  obtain ⟨u, hu⟩ := exists_rightIsometry_of_range_eq _ _ hr
  refine ⟨u, fun a => ?_⟩
  apply ext_inner_left ℝ
  intro x
  have he := u.inner_map_map x (u.symm (normalizedFrameRows w a))
  rw [LinearIsometryEquiv.apply_symm_apply, inner_normalizedFrameRows] at he
  rw [inner_normalizedFrameRows, ← he]
  change Real.sqrt (N : ℝ) * (orthonormalFrameMap v hv x) a =
    Real.sqrt (N : ℝ) * (orthonormalFrameMap w hw (u x)) a
  rw [hu x]

/-- Regard the entries of a row sample as a family of Hilbert-space columns. -/
def frameColumns (r : Fin N → Hilb ℝ d) (i : Fin d) : Hilb ℝ N :=
  WithLp.toLp 2 (fun a => r a i)

private theorem span_rescale_columns (v : Fin d → Hilb ℝ N) {c : ℝ} (hc : c ≠ 0) :
    Submodule.span ℝ (Set.range fun i => c • v i) = Submodule.span ℝ (Set.range v) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hz : c • v i ∈ Submodule.span ℝ (Set.range fun i => c • v i) :=
      Submodule.subset_span (Set.mem_range_self i)
    change v i ∈ Submodule.span ℝ (Set.range fun j => c • v j)
    rw [← inv_smul_smul₀ hc (v i)]
    exact Submodule.smul_mem _ _ hz

private theorem frameColumns_comp_le (r : Fin N → Hilb ℝ d) (C : Hilb ℝ d →ₗ[ℝ] Hilb ℝ d) :
    Submodule.span ℝ (Set.range (frameColumns (C ∘ r))) ≤
      Submodule.span ℝ (Set.range (frameColumns r)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have he : frameColumns (C ∘ r) i = ∑ j, (C (unitVec ℝ j)) i • frameColumns r j := by
    apply PiLp.ext
    intro a
    let q := (EuclideanSpace.proj i).toLinearMap.comp C
    have h := congrArg q (euclidean_sum_unitVec (r a))
    simp only [map_sum, map_smul, smul_eq_mul] at h
    change (C (r a)) i = (EuclideanSpace.proj a) (∑ j, (C (unitVec ℝ j)) i • frameColumns r j)
    rw [map_sum]
    refine h.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_smul]
    exact mul_comm _ _
  rw [he]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

/-- Exact sample covariance produces an orthonormal column frame, and a
linear correction of the rows preserves the raw column span. -/
theorem exists_frameOf_correctedRows (hN : 0 < N) (r : Fin N → Hilb ℝ d)
    (C : Hilb ℝ d →ₗ[ℝ] Hilb ℝ d)
    (hcov : ∀ i j : Fin d, (∑ a, C (r a) i * C (r a) j) / (N : ℝ) = if i = j then 1 else 0) :
    ∃ v : Fin d → Hilb ℝ N, Orthonormal ℝ v ∧
      Submodule.span ℝ (Set.range v) = Submodule.span ℝ (Set.range (frameColumns r)) ∧
      normalizedFrameRows v = C ∘ r := by
  classical
  have hn : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  let v (i : Fin d) : Hilb ℝ N := (Real.sqrt (N : ℝ))⁻¹ • frameColumns (C ∘ r) i
  have hv : Orthonormal ℝ v := by
    apply orthonormal_iff_ite.mpr
    intro i j
    change ⟪(Real.sqrt (N : ℝ))⁻¹ • frameColumns (C ∘ r) i,
      (Real.sqrt (N : ℝ))⁻¹ • frameColumns (C ∘ r) j⟫_ℝ = _
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg N), ← hcov i j, PiLp.inner_apply, div_eq_inv_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    change ⟪C (r a) i, C (r a) j⟫_ℝ = C (r a) i * C (r a) j
    simp [RCLike.inner_apply, mul_comm]
  refine ⟨v, hv, ?_, ?_⟩
  · apply Submodule.eq_of_le_of_finrank_le
    · exact (le_of_eq (span_rescale_columns _ (inv_ne_zero hn.ne'))).trans (frameColumns_comp_le r C)
    · rw [finrank_span_eq_card hv.linearIndependent]
      exact finrank_range_le_card (frameColumns r)
  · funext a
    apply PiLp.ext
    intro i
    change Real.sqrt (N : ℝ) * ((Real.sqrt (N : ℝ))⁻¹ * C (r a) i) = C (r a) i
    rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]

def normalizedBasisRows (b : OrthonormalBasis ι ℝ (Hilb ℝ N)) (e : Fin d ↪ ι)
    (a : Fin N) : Hilb ℝ d :=
  normalizedFrameRows (b ∘ e) a

theorem blockOfOrthonormalBasis_row (hN : 0 < N)
    (b : OrthonormalBasis ι ℝ (Hilb ℝ N)) (s t : Set ι) (e : Fin d ↪ ι)
    (a : Fin N) : (blockOfOrthonormalBasis hN b s t e).row a = normalizedBasisRows b e a := by
  apply PiLp.ext
  intro i
  exact blockOfOrthonormalBasis_row_apply hN b s t e a i

/-- Changing the domain frame by an isometry transforms the coordinate rows
by the inverse isometry. -/
theorem blockRows_changeOfBasis (A B : ACBlock d) (a : Fin A.N) (b : Fin B.N)
    (u : Hilb ℝ d ≃ₗᵢ[ℝ] Hilb ℝ d) (h : ∀ x, A.I x a = B.I (u x) b) :
    A.row a = u.symm (B.row b) := by
  apply ext_inner_left ℝ
  intro x
  calc
    ⟪x, A.row a⟫_ℝ = A.I x a := inner_row A x a
    _ = B.I (u x) b := h x
    _ = ⟪u x, B.row b⟫_ℝ := (inner_row B (u x) b).symm
    _ = ⟪x, u.symm (B.row b)⟫_ℝ := by
      simpa only [LinearIsometryEquiv.apply_symm_apply] using
        u.inner_map_map x (u.symm (B.row b))

theorem normalizedBasisRows_changeOfBasis {ι' : Type} [Fintype ι'] (hN : 0 < N)
    (b : OrthonormalBasis ι ℝ (Hilb ℝ N)) (b' : OrthonormalBasis ι' ℝ (Hilb ℝ N))
    (e : Fin d ↪ ι) (e' : Fin d ↪ ι')
    (h : orthoBasisPart b (Set.range e) = orthoBasisPart b' (Set.range e')) :
    ∃ u : Hilb ℝ d ≃ₗᵢ[ℝ] Hilb ℝ d,
      ∀ a, normalizedBasisRows b e a = u.symm (normalizedBasisRows b' e' a) := by
  have heq : LinearMap.range (middleBasisFrame b e).toLinearMap =
      LinearMap.range (middleBasisFrame b' e').toLinearMap := by
    rw [middleBasisFrame_range, middleBasisFrame_range, h]
  obtain ⟨u, hu⟩ := exists_rightIsometry_of_range_eq _ _ heq
  refine ⟨u, fun a => ?_⟩
  rw [← blockOfOrthonormalBasis_row hN b ∅ ∅ e a,
    ← blockOfOrthonormalBasis_row hN b' ∅ ∅ e' a]
  apply blockRows_changeOfBasis
  intro x
  change (hilbertCoordinates N (Real.sqrt (N : ℝ) • middleBasisFrame b e x)) a =
    (hilbertCoordinates N (Real.sqrt (N : ℝ) • middleBasisFrame b' e' (u x))) a
  rw [hu x]

/-- A small average change in the rows changes each unit Lipschitz average
by at most the same amount. -/
theorem rowAverage_lipschitz_perturbation (r q : Fin N → Hilb ℝ d)
    (φ : Hilb ℝ d → ℝ) (hφ : LipschitzWith 1 φ) :
    |(∑ a, φ (r a)) / (N : ℝ) - (∑ a, φ (q a)) / (N : ℝ)| ≤
      (∑ a, ‖r a - q a‖) / (N : ℝ) := by
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div,
    abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have hlip := hφ.dist_le_mul (r a) (q a)
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
  exact hlip.trans_eq (dist_eq_norm _ _)

theorem blockOfOrthonormalBasis_rowError_of_unit (hN : 0 < N)
    (b : OrthonormalBasis ι ℝ (Hilb ℝ N)) (s t : Set ι) (e : Fin d ↪ ι) (j : ℕ)
    (h : ∀ φ : Hilb ℝ d → ℝ, LipschitzWith 1 φ → φ 0 = 0 →
      |(∑ a, φ (normalizedBasisRows b e a)) / (N : ℝ) -
        ∫ x, φ x ∂(stdGaussian (Hilb ℝ d))| ≤ (1 / 2 : ℝ) ^ j) :
    RowError (blockOfOrthonormalBasis hN b s t e) j := by
  intro φ L hφ hhom
  have hφ₀ : φ 0 = 0 := by simpa using hhom 0 (by norm_num) 0
  have havg : (blockOfOrthonormalBasis hN b s t e).rowAverage φ =
      (∑ a, φ (normalizedBasisRows b e a)) / (N : ℝ) := by
    change (∑ a : Fin N, φ ((blockOfOrthonormalBasis hN b s t e).row a)) / (N : ℝ) = _
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [blockOfOrthonormalBasis_row hN b s t e a]
  by_cases hL : L = 0
  · subst L
    have hzero (x : Hilb ℝ d) : φ x = 0 := by
      have hz := hφ.dist_le_mul x 0
      simp only [hφ₀, NNReal.coe_zero, zero_mul] at hz
      exact eq_of_dist_eq_zero (le_antisymm hz dist_nonneg)
    simp [havg, hzero]
  · have hLpos : 0 < (L : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero hL)
    let ψ (x : Hilb ℝ d) := φ x / (L : ℝ)
    have hψ : LipschitzWith 1 ψ := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [NNReal.coe_one, one_mul, Real.dist_eq,
        show ψ x - ψ y = (φ x - φ y) / (L : ℝ) by dsimp [ψ]; ring,
        abs_div, abs_of_pos hLpos, div_le_iff₀ hLpos, mul_comm, ← Real.dist_eq]
      exact hφ.dist_le_mul x y
    have hψavg := h ψ hψ (by simp [ψ, hφ₀])
    rw [havg]
    dsimp only [ψ] at hψavg
    rw [← Finset.sum_div, div_right_comm _ (L : ℝ) (N : ℝ), integral_div,
      ← sub_div, abs_div, abs_of_pos hLpos, div_le_iff₀ hLpos, mul_comm] at hψavg
    exact hψavg

theorem blockOfOrthonormalBasis_V (hN : 0 < N)
    (b : OrthonormalBasis ι ℝ (Hilb ℝ N)) (s t : Set ι) (e : Fin d ↪ ι) :
    (blockOfOrthonormalBasis hN b s t e).V =
      (orthoBasisPart b (s ∪ Set.range e)).map (hilbertCoordinates N).toLinearMap := by
  unfold ACBlock.V
  rw [blockOfOrthonormalBasis_middle]
  change (orthoBasisPart b s).map (hilbertCoordinates N).toLinearMap ⊔
      (orthoBasisPart b (Set.range e)).map (hilbertCoordinates N).toLinearMap = _
  rw [← Submodule.map_sup]
  simp only [orthoBasisPart, Set.image_union, Submodule.span_union]

theorem blockOfOrthonormalBasis_S (hN : 0 < N)
    (b : OrthonormalBasis ι ℝ (Hilb ℝ N)) (s t : Set ι) (e : Fin d ↪ ι) :
    (blockOfOrthonormalBasis hN b s t e).S =
      (orthoBasisPart b (Set.range e ∪ t)).map (hilbertCoordinates N).toLinearMap := by
  unfold ACBlock.S
  rw [blockOfOrthonormalBasis_middle]
  change (orthoBasisPart b (Set.range e)).map (hilbertCoordinates N).toLinearMap ⊔
      (orthoBasisPart b t).map (hilbertCoordinates N).toLinearMap = _
  rw [← Submodule.map_sup]
  simp only [orthoBasisPart, Set.image_union, Submodule.span_union]

theorem blockOfOrthonormalBasis_meanPair (hN : 0 < N)
    (b : OrthonormalBasis ι ℝ (Hilb ℝ N)) (s t : Set ι) (e : Fin d ↪ ι)
    (x : Hilb ℝ d) :
    meanPair ((blockOfOrthonormalBasis hN b s t e).I x)
      ((blockOfOrthonormalBasis hN b s t e).I x) = ‖x‖ ^ 2 := by
  let y := middleBasisFrame b e x
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  change meanPair (hilbertCoordinates N (Real.sqrt (N : ℝ) • y))
    (hilbertCoordinates N (Real.sqrt (N : ℝ) • y)) = _
  rw [meanPair_hilbertCoordinates, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    ← pow_two, Real.sq_sqrt hn.le, real_inner_self_eq_norm_sq,
    show ‖y‖ = ‖x‖ from (middleBasisFrame b e).norm_map x]
  field_simp

theorem blockOfOrthonormalBasis_invariant (hN : 0 < N)
    (b : OrthonormalBasis ι ℝ (Hilb ℝ N)) (s t : Set ι) (e : Fin d ↪ ι)
    (hs : Disjoint s (Set.range e)) (ht : Disjoint (Set.range e) t) (hst : Disjoint s t)
    (hcover : ∀ i, i ∈ s ∨ i ∈ Set.range e ∨ i ∈ t) {κ : ℝ}
    (hV : ∀ z ∈ (blockOfOrthonormalBasis hN b s t e).V,
      κ * Real.sqrt (meanPair z z) ≤ meanL1 z)
    (hS : ∀ z ∈ (blockOfOrthonormalBasis hN b s t e).S,
      κ * Real.sqrt (meanPair z z) ≤ meanL1 z)
    (hR : ∀ z ∈ (blockOfOrthonormalBasis hN b s t e).R,
      κ * Real.sqrt (meanPair z z) ≤ meanL1 z) :
    BlockInvariant κ (blockOfOrthonormalBasis hN b s t e) := by
  let A := blockOfOrthonormalBasis hN b s t e
  have hW : A.W = (orthoBasisPart b s).map (hilbertCoordinates N).toLinearMap := rfl
  have hH := blockOfOrthonormalBasis_middle hN b s t e
  have hR' : A.R = (orthoBasisPart b t).map (hilbertCoordinates N).toLinearMap := rfl
  change BlockInvariant κ A
  refine ⟨⟨blockOfOrthonormalBasis_meanPair hN b s t e, ?_, ?_, ?_, ?_, ?_⟩, hR⟩
  · change (A.W ⊔ A.H) ⊔ A.R = ⊤
    rw [hW, hR', show A.H = _ from hH]
    change ((orthoBasisPart b s).map (hilbertCoordinates N).toLinearMap ⊔
        (orthoBasisPart b (Set.range e)).map (hilbertCoordinates N).toLinearMap) ⊔
        (orthoBasisPart b t).map (hilbertCoordinates N).toLinearMap = ⊤
    rw [← Submodule.map_sup, ← Submodule.map_sup, orthoBasisPart_cover b hcover, Submodule.map_top,
      LinearMap.range_eq_top.mpr (hilbertCoordinates N).surjective]
  · exact hW.symm ▸ hH.symm ▸ meanOrthogonal_map_hilbertCoordinates (orthoBasisPart_isOrtho b hs)
  · exact hH.symm ▸ hR'.symm ▸ meanOrthogonal_map_hilbertCoordinates (orthoBasisPart_isOrtho b ht)
  · exact hW.symm ▸ hR'.symm ▸ meanOrthogonal_map_hilbertCoordinates (orthoBasisPart_isOrtho b hst)
  · rintro z (hz | hz)
    · exact hV z hz
    · exact hS z hz

end ScalarPlusNuclear.Proofs
