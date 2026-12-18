import ScalarPlusNuclear.Proofs.GaussianFrameRowSampling
import ScalarPlusNuclear.Proofs.HaarKashinSampling
import ScalarPlusNuclear.Proofs.BlockSparseSampling
import ScalarPlusNuclear.Proofs.SparseProjectionHaarMatrix

noncomputable section

open Filter Set MeasureTheory InnerProductSpace
open scoped ENNReal Topology

namespace ScalarPlusNuclear.Proofs

def haarBlockDim (d m : ℕ) : ℕ := (m + 1) + d + (m + 1)

theorem tendsto_haarBlockDim (d : ℕ) : Tendsto (haarBlockDim d) atTop atTop := by
  refine tendsto_atTop.mpr fun k => (eventually_ge_atTop k).mono fun m hm => ?_
  unfold haarBlockDim
  omega

private def indexInterval {n : ℕ} (start len : ℕ) (hlen : start + len ≤ n) : Fin len ↪ Fin n where
  toFun i := ⟨start + i.val, by omega⟩
  inj' i j h := Fin.ext (show i.val = j.val by
    have he := congrArg Fin.val h
    change start + i.val = start + j.val at he
    omega)

private theorem mem_range_indexInterval {n start len : ℕ} (hlen : start + len ≤ n) (i : Fin n) :
    i ∈ range (indexInterval start len hlen) ↔ start ≤ i.val ∧ i.val < start + len := by
  constructor
  · rintro ⟨j, rfl⟩
    change start ≤ start + j.val ∧ start + j.val < start + len
    omega
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨i.val - start, by omega⟩, Fin.ext ?_⟩
    change start + (i.val - start) = i.val
    omega

def haarWColumns (d m : ℕ) : Fin (m + 1) ↪ Fin (haarBlockDim d m) :=
  indexInterval 0 (m + 1) (by unfold haarBlockDim; omega)

def haarMiddleColumns (d m : ℕ) : Fin d ↪ Fin (haarBlockDim d m) :=
  indexInterval (m + 1) d (by unfold haarBlockDim; omega)

def haarRColumns (d m : ℕ) : Fin (m + 1) ↪ Fin (haarBlockDim d m) :=
  indexInterval (m + 1 + d) (m + 1) (by unfold haarBlockDim; omega)

def haarVColumns (d m : ℕ) : Fin (m + 1 + d) ↪ Fin (haarBlockDim d m) :=
  indexInterval 0 (m + 1 + d) (by unfold haarBlockDim; omega)

def haarSColumns (d m : ℕ) : Fin (d + (m + 1)) ↪ Fin (haarBlockDim d m) :=
  indexInterval (m + 1) (d + (m + 1)) (by unfold haarBlockDim; omega)

def haarVCoordinates (d m : ℕ) : Fin (m + 1 + d) ⊕ Fin (m + 1) ≃ Fin (haarBlockDim d m) :=
  finSumFinEquiv

def haarSCoordinates (d m : ℕ) : Fin (d + (m + 1)) ⊕ Fin (m + 1) ≃ Fin (haarBlockDim d m) :=
  (Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc _ _ _).symm))

@[simp] theorem haarVCoordinates_inl (d m : ℕ) (i : Fin (m + 1 + d)) :
    haarVCoordinates d m (.inl i) = haarVColumns d m i := Fin.ext (Nat.zero_add _).symm

@[simp] theorem haarSCoordinates_inl (d m : ℕ) (i : Fin (d + (m + 1))) :
    haarSCoordinates d m (.inl i) = haarSColumns d m i := Fin.ext rfl

private theorem range_haarVColumns (d m : ℕ) :
    range (haarWColumns d m) ∪ range (haarMiddleColumns d m) = range (haarVColumns d m) := by
  ext i
  simp only [haarWColumns, haarMiddleColumns, haarVColumns, mem_union, mem_range_indexInterval]
  omega

private theorem range_haarSColumns (d m : ℕ) :
    range (haarMiddleColumns d m) ∪ range (haarRColumns d m) = range (haarSColumns d m) := by
  ext i
  simp only [haarMiddleColumns, haarRColumns, haarSColumns, mem_union, mem_range_indexInterval]
  omega

private def haarBasis {n : ℕ} (u : OrthogonalFrame n) : OrthonormalBasis (Fin n) ℝ (Hilb ℝ n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).map (orthogonalFrameAction u)

private theorem haarBasis_apply {n : ℕ} (u : OrthogonalFrame n) (i : Fin n) :
    haarBasis u i = orthogonalFrameAction u (unitVec ℝ i) := by
  simp only [haarBasis, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply, unitVec]

private theorem orthoBasisPart_haarBasis {n k : ℕ} (u : OrthogonalFrame n) (e : Fin k ↪ Fin n) :
    orthoBasisPart (haarBasis u) (range e) = haarSelectedSpan e u := by
  simp only [orthoBasisPart, ← range_comp, haarSelectedSpan]
  apply congrArg (fun f : Fin k → Hilb ℝ n => Submodule.span ℝ (range f))
  funext i
  exact haarBasis_apply u (e i)

def haarACBlock (d m : ℕ) (u : OrthogonalFrame (haarBlockDim d m)) : ACBlock d :=
  blockOfOrthonormalBasis (by unfold haarBlockDim; omega) (haarBasis u)
    (range (haarWColumns d m)) (range (haarRColumns d m)) (haarMiddleColumns d m)

private theorem euclideanSubmodule_hilbertCoordinates {n : ℕ} (U : Submodule ℝ (Hilb ℝ n)) :
    euclideanSubmodule (U.map (hilbertCoordinates n).toLinearMap) = U := by
  change (U.map (hilbertCoordinates n).toLinearMap).map (hilbertCoordinates n).symm.toLinearMap = U
  rw [← Submodule.map_comp, LinearEquiv.symm_comp, Submodule.map_id]

theorem haarACBlock_V (d m : ℕ) (u : OrthogonalFrame (haarBlockDim d m)) :
    euclideanSubmodule (haarACBlock d m u).V = haarSelectedSpan (haarVColumns d m) u := by
  have hV := blockOfOrthonormalBasis_V (N := haarBlockDim d m) (haarACBlock d m u).positive (haarBasis u)
    (range (haarWColumns d m)) (range (haarRColumns d m)) (haarMiddleColumns d m)
  refine (congrArg (euclideanSubmodule (n := haarBlockDim d m)) hV).trans ?_
  rw [range_haarVColumns, euclideanSubmodule_hilbertCoordinates, orthoBasisPart_haarBasis]

theorem haarACBlock_S (d m : ℕ) (u : OrthogonalFrame (haarBlockDim d m)) :
    euclideanSubmodule (haarACBlock d m u).S = haarSelectedSpan (haarSColumns d m) u := by
  have hS := blockOfOrthonormalBasis_S (N := haarBlockDim d m) (haarACBlock d m u).positive (haarBasis u)
    (range (haarWColumns d m)) (range (haarRColumns d m)) (haarMiddleColumns d m)
  refine (congrArg (euclideanSubmodule (n := haarBlockDim d m)) hS).trans ?_
  rw [range_haarSColumns, euclideanSubmodule_hilbertCoordinates, orthoBasisPart_haarBasis]

theorem haarACBlock_R (d m : ℕ) (u : OrthogonalFrame (haarBlockDim d m)) :
    euclideanSubmodule (haarACBlock d m u).R = haarSelectedSpan (haarRColumns d m) u := by
  change euclideanSubmodule ((orthoBasisPart (haarBasis u) (range (haarRColumns d m))).map
    (hilbertCoordinates (haarBlockDim d m)).toLinearMap) = _
  rw [euclideanSubmodule_hilbertCoordinates, orthoBasisPart_haarBasis]

private theorem haarACBlock_rows (d m : ℕ) (u : OrthogonalFrame (haarBlockDim d m)) :
    (haarACBlock d m u).row = normalizedFrameRows
      (orthogonalFramesAct u (fun i => unitVec ℝ (haarMiddleColumns d m i))) := by
  funext a
  refine (blockOfOrthonormalBasis_row (haarACBlock d m u).positive (haarBasis u)
    (range (haarWColumns d m)) (range (haarRColumns d m)) (haarMiddleColumns d m) a).trans ?_
  change normalizedFrameRows (haarBasis u ∘ haarMiddleColumns d m) a = _
  apply congrArg (fun f : Fin d → Hilb ℝ (haarBlockDim d m) => normalizedFrameRows f a)
  funext i
  exact haarBasis_apply u (haarMiddleColumns d m i)

private theorem kashin_of_euclideanSubmodule {n : ℕ} {U : Submodule ℝ (Coordinates n)} {κ : ℝ}
    (h : EuclideanKashin κ (euclideanSubmodule U)) :
    ∀ z ∈ U, κ * Real.sqrt (meanPair z z) ≤ meanL1 z := by
  intro z hz
  exact h (WithLp.toLp 2 z) ((mem_euclideanSubmodule U _).mpr hz)

theorem haarACBlock_invariant (d m : ℕ) (u : OrthogonalFrame (haarBlockDim d m)) {κ : ℝ}
    (hV : EuclideanKashin κ (haarSelectedSpan (haarVColumns d m) u))
    (hS : EuclideanKashin κ (haarSelectedSpan (haarSColumns d m) u))
    (hR : EuclideanKashin κ (haarSelectedSpan (haarRColumns d m) u)) :
    BlockInvariant κ (haarACBlock d m u) := by
  rw [← haarACBlock_V] at hV
  rw [← haarACBlock_S] at hS
  rw [← haarACBlock_R] at hR
  refine blockOfOrthonormalBasis_invariant _ _ _ _ _ ?_ ?_ ?_ ?_
    (kashin_of_euclideanSubmodule hV) (kashin_of_euclideanSubmodule hS) (kashin_of_euclideanSubmodule hR)
  · rw [Set.disjoint_left]
    intro i
    simp only [haarWColumns, haarMiddleColumns, mem_range_indexInterval]
    omega
  · rw [Set.disjoint_left]
    intro i
    simp only [haarMiddleColumns, haarRColumns, mem_range_indexInterval]
    omega
  · rw [Set.disjoint_left]
    intro i
    simp only [haarWColumns, haarRColumns, mem_range_indexInterval]
    omega
  · intro i
    have hi := i.isLt
    unfold haarBlockDim at hi
    simp only [haarWColumns, haarMiddleColumns, haarRColumns, mem_range_indexInterval]
    omega

theorem tendsto_haarACBlock_bad_rowError (d j : ℕ) :
    Tendsto (fun m => orthogonalHaar (haarBlockDim d m) {u | ¬ RowError (haarACBlock d m u) j})
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun r hr => (not_lt_of_ge (show 0 ≤ r from zero_le) hr).elim, ?_⟩
  intro δ hδ
  filter_upwards [(tendsto_haarBlockDim d).eventually
    (eventually_orthogonalHaar_badRows_lt d (show 0 < (1 / 2 : ℝ) ^ j by positivity) hδ)] with m hm
  refine (measure_mono ?_).trans_lt (hm (haarMiddleColumns d m))
  intro u hu hrows
  apply hu
  apply rowError_of_row_mem_gaussianRowBound
  rw [haarACBlock_rows]
  exact hrows

theorem tendsto_haarACBlock_bad_invariant (d : ℕ) :
    Tendsto (fun m => orthogonalHaar (haarBlockDim d m)
      {u | ¬ BlockInvariant gaussianKashinConstant (haarACBlock d m u)}) atTop (𝓝 0) := by
  let K (n : ℕ) := 2 * ENNReal.ofReal ((1 / 16 : ℝ) ^ n + (1 / 8 : ℝ) ^ n)
  have hK : Tendsto (fun m => K (haarBlockDim d m)) atTop (𝓝 0) :=
    tendsto_haarKashin_bound.comp (tendsto_haarBlockDim d)
  have hsum : Tendsto (fun m => K (haarBlockDim d m) + K (haarBlockDim d m) + K (haarBlockDim d m))
      atTop (𝓝 0) := by simpa using (hK.add hK).add hK
  apply tendsto_order.mpr
  refine ⟨fun r hr => (not_lt_of_ge (show 0 ≤ r from zero_le) hr).elim, ?_⟩
  intro δ hδ
  filter_upwards [(tendsto_order.mp hsum).2 δ hδ, eventually_ge_atTop d] with m hm hdm
  have hn : 0 < haarBlockDim d m := by unfold haarBlockDim; omega
  let BV := {u | ¬ EuclideanKashin gaussianKashinConstant (haarSelectedSpan (haarVColumns d m) u)}
  let BS := {u | ¬ EuclideanKashin gaussianKashinConstant (haarSelectedSpan (haarSColumns d m) u)}
  let BR := {u | ¬ EuclideanKashin gaussianKashinConstant (haarSelectedSpan (haarRColumns d m) u)}
  let μ := orthogonalHaar (haarBlockDim d m)
  have hv : μ BV ≤ K (haarBlockDim d m) := orthogonalHaar_kashin_bad_probability (haarVColumns d m) hn
    (by unfold haarBlockDim; omega)
  have hs : μ BS ≤ K (haarBlockDim d m) := orthogonalHaar_kashin_bad_probability (haarSColumns d m) hn
    (by unfold haarBlockDim; omega)
  have hr : μ BR ≤ K (haarBlockDim d m) := orthogonalHaar_kashin_bad_probability (haarRColumns d m) hn
    (by unfold haarBlockDim; omega)
  have he : {u | ¬ BlockInvariant gaussianKashinConstant (haarACBlock d m u)} ⊆ BV ∪ BS ∪ BR := by
    intro u hu
    by_contra h
    apply hu
    simp only [mem_union, BV, BS, BR, mem_ofPred_eq, not_or, not_not] at h
    exact haarACBlock_invariant d m u h.1.1 h.1.2 h.2
  exact ((measure_mono he).trans (((measure_union_le (BV ∪ BS) BR).trans
    (add_le_add (measure_union_le BV BS) le_rfl)).trans (add_le_add (add_le_add hv hs) hr))).trans_lt hm

/-- The Haar projection estimate gives the recursively admissible block sequence. -/
theorem lemma21_of_haar_sparseColumnProjectionUpper {σ : ℝ} (hσ : 0 < σ)
    (hUpper : ∀ {q : ℕ}, 0 < q → ∀ d (Q : Submodule ℝ (Hilb ℝ q)),
      Tendsto (fun m => orthogonalHaar (haarBlockDim d m) {u | ¬ SparseColumnProjectionUpper
        (haarSelectedSpan (haarSColumns d m) u) Q σ (2 / 3) ((gaussianKashinConstant / 8) ^ 2 / 6)})
        atTop (𝓝 0) ∧
      Tendsto (fun m => orthogonalHaar (haarBlockDim d m) {u | ¬ SparseColumnProjectionUpper
        (haarSelectedSpan (haarVColumns d m) u) Q σ (2 / 3) ((gaussianKashinConstant / 8) ^ 2 / 6)})
        atTop (𝓝 0)) : ScalarPlusNuclear.Lemma21 := by
  obtain ⟨β, δ, γ, M, hβ, hδ, hγ, hM, hσ', hβ', hδ', hξ, hγ', hExt⟩ :=
    exists_sparse_block_thresholds gaussianKashinConstant_pos gaussianKashinConstant_le_one hσ
  apply lemma21_of_oneBlockExistence gaussianKashinConstant_pos hM
  intro past previous hPrev d _
  refine exists_block_of_sparse_failure_probabilities hExt previous hPrev
    (fun m => orthogonalHaar (haarBlockDim d m)) (haarACBlock d)
    (tendsto_haarACBlock_bad_invariant d) (tendsto_haarACBlock_bad_rowError d past.length) ?_ ?_
  · intro i
    have hK := (euclideanBlock_Kashin (previous i) (hPrev i)).1
    simp only [haarACBlock_S]
    exact tendsto_measure_bad_deletionSparseLower_of_sparseColumnProjectionUpper
      (previous i).positive (euclideanSubmodule (previous i).V)
      gaussianKashinConstant_pos gaussianKashinConstant_le_one hδ.le hβ' hδ' hσ'
      (by norm_num) hξ hγ.le hγ' hK _ _
      (fun t => (hUpper (previous i).positive d ((maskedSubmodule t (euclideanSubmodule (previous i).V))ᗮ)).1)
  · intro i
    have hK := (euclideanBlock_Kashin (previous i) (hPrev i)).2.2
    simp only [haarACBlock_V]
    exact tendsto_measure_bad_deletionSparseLower_of_sparseColumnProjectionUpper
      (previous i).positive (euclideanSubmodule (previous i).R)
      gaussianKashinConstant_pos gaussianKashinConstant_le_one hδ.le hβ' hδ' hσ'
      (by norm_num) hξ hγ.le hγ' hK _ _
      (fun t => (hUpper (previous i).positive d ((maskedSubmodule t (euclideanSubmodule (previous i).R))ᗮ)).2)

private theorem eventually_haarRankRatio_le (d : ℕ) (k : ℕ → ℕ)
    (hk : ∀ m, k m ≤ m + 1 + d) :
    ∀ᶠ m in atTop, (k m : ℝ) / (haarBlockDim d m : ℝ) ≤ 2 / 3 := by
  filter_upwards [eventually_ge_atTop d] with m hm
  have hN : 0 < haarBlockDim d m := by unfold haarBlockDim; omega
  have hratio : 3 * k m ≤ 2 * haarBlockDim d m := by
    have hkm := hk m
    unfold haarBlockDim
    omega
  have hratio' : (3 : ℝ) * (k m : ℝ) ≤ 2 * (haarBlockDim d m : ℝ) := by
    exact_mod_cast hratio
  rw [div_le_iff₀ (Nat.cast_pos.mpr hN)]
  linarith

theorem lemma21_of_haar_gram
    (h : ∃ σ : ℝ, 0 < σ ∧ ∀ {q : ℕ} (Q : Submodule ℝ (Hilb ℝ q))
      (D : Matrix (Fin q) (Fin q) ℝ), ‖frobeniusEncode D‖ ^ 2 ≤ 2 →
      ∀ {k r N : ℕ → ℕ} (e : ∀ n, Fin (k n) ⊕ Fin (r n) ≃ Fin (N n)),
        Tendsto N atTop atTop → (∀ᶠ n in atTop, 0 < k n) →
        Tendsto (fun n => orthogonalHaar (N n) {u | ¬ CenteredSparseProjectionGramBound
          (u.val * matrixPadLeft (e n) 1 * star u.val) (submoduleProjectionMatrix Q) D σ
          ((k n : ℝ) / (N n : ℝ)) ((gaussianKashinConstant / 8) ^ 2 / 6)}) atTop (𝓝 0)) :
    ScalarPlusNuclear.Lemma21 := by
  obtain ⟨σ, hσ, hGram⟩ := h
  refine lemma21_of_haar_sparseColumnProjectionUpper hσ ?_
  intro q hq d Q
  let S (m : ℕ) := d + (m + 1)
  let V (m : ℕ) := m + 1 + d
  let N := haarBlockDim d
  have hS := tendsto_measure_bad_sparseColumnProjectionUpper_of_haar_gram hq Q (haarSCoordinates d)
    (fun m => (S m : ℝ) / (N m : ℝ))
    (eventually_haarRankRatio_le d S (fun m => by dsimp [S]; omega))
    (fun D hD => hGram Q D hD (haarSCoordinates d) (tendsto_haarBlockDim d)
      (Eventually.of_forall fun m => by omega))
  have hV := tendsto_measure_bad_sparseColumnProjectionUpper_of_haar_gram hq Q (haarVCoordinates d)
    (fun m => (V m : ℝ) / (N m : ℝ))
    (eventually_haarRankRatio_le d V (fun _ => le_rfl))
    (fun D hD => hGram Q D hD (haarVCoordinates d) (tendsto_haarBlockDim d)
      (Eventually.of_forall fun m => by omega))
  exact ⟨by simpa only [haarSelectedSpan, haarSCoordinates_inl] using hS,
    by simpa only [haarSelectedSpan, haarVCoordinates_inl] using hV⟩

end ScalarPlusNuclear.Proofs
