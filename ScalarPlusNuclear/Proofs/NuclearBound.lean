import ScalarPlusNuclear.Proofs.CompactOperators
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section

open Function Set Filter Topology

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private structure Atom (𝕜 X : Type) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] where
  functional : Dual 𝕜 X
  vector : X
  norm_functional : ‖functional‖ ≤ 1
  norm_vector : ‖vector‖ ≤ 1
  index : ℕ

private abbrev Coefficients (𝕜 X : Type) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :=
  lp (fun _ : Atom 𝕜 X => 𝕜) 1

private def atomMap (i : Atom 𝕜 X) : Operators 𝕜 X := i.functional.smulRight i.vector

private theorem cost_le (i : Atom 𝕜 X) (a : 𝕜) :
    ‖a • i.functional‖ * ‖i.vector‖ ≤ ‖a‖ := by
  rw [norm_smul, mul_assoc]
  exact mul_le_of_le_one_right (norm_nonneg a) <| by
    simpa only [one_mul] using mul_le_mul i.norm_functional i.norm_vector (norm_nonneg _) zero_le_one

private theorem weightedAtom_eq (i : Atom 𝕜 X) (a : 𝕜) :
    a • atomMap i = (a • i.functional).smulRight i.vector := by
  ext z
  exact (mul_smul a (i.functional z) i.vector).symm

private theorem summable_norm_coefficients (c : Coefficients 𝕜 X) : Summable (fun i => ‖c i‖) := by
  simpa using (lp.memℓp c).summable (by norm_num : 0 < (1 : ENNReal).toReal)

private theorem norm_coefficients (c : Coefficients 𝕜 X) : (∑' i, ‖c i‖) = ‖c‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal) c]
  simp

variable [CompleteSpace X]

private theorem summable_weightedAtoms (c : Coefficients 𝕜 X) :
    Summable (fun i => c i • atomMap i) := by
  apply Summable.of_norm_bounded (summable_norm_coefficients c)
  intro i
  rw [weightedAtom_eq, ContinuousLinearMap.norm_smulRight_apply]
  exact cost_le i (c i)

/-- Add the weighted rank-one operators associated to an absolutely summable coefficient family. -/
private def atomSum : Coefficients 𝕜 X →L[𝕜] compactEndomorphisms 𝕜 X := by
  let sum (c : Coefficients 𝕜 X) : Operators 𝕜 X := ∑' i, c i • atomMap i
  have hc (c : Coefficients 𝕜 X) : IsCompactOperator (sum c) := by
    apply isCompactOperator_of_tendsto (summable_weightedAtoms c).hasSum
    apply Eventually.of_forall
    intro s
    apply isFiniteRank_isCompactOperator
    simpa only [weightedAtom_eq] using isFiniteRank_sum_smulRight s
      (fun i => c i • i.functional) (fun i => i.vector)
  let L : Coefficients 𝕜 X →ₗ[𝕜] compactEndomorphisms 𝕜 X := {
    toFun c := ⟨sum c, hc c⟩
    map_add' c d := by
      apply Subtype.ext
      change sum (c + d) = sum c + sum d
      simpa only [sum, lp.coeFn_add, Pi.add_apply, add_smul] using
        (summable_weightedAtoms c).tsum_add (summable_weightedAtoms d)
    map_smul' a c := by
      apply Subtype.ext
      change sum (a • c) = a • sum c
      simpa only [sum, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul] using
        (summable_weightedAtoms c).tsum_const_smul a }
  refine L.mkContinuous 1 fun c => ?_
  change ‖sum c‖ ≤ 1 * ‖c‖
  rw [one_mul, ← norm_coefficients]
  apply (summable_weightedAtoms c).hasSum.norm_le_of_bounded (summable_norm_coefficients c).hasSum
  intro i
  rw [weightedAtom_eq, ContinuousLinearMap.norm_smulRight_apply]
  exact cost_le i (c i)

private def normalized {V : Type} [NormedAddCommGroup V] [NormedSpace 𝕜 V] (x : V) : V :=
  ((‖x‖⁻¹ : ℝ) : 𝕜) • x

private theorem norm_normalized_le {V : Type} [NormedAddCommGroup V] [NormedSpace 𝕜 V] (x : V) :
    ‖normalized (𝕜 := 𝕜) x‖ ≤ 1 := by
  rw [normalized, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  by_cases h : ‖x‖ = 0
  · simp [h]
  · rw [inv_mul_cancel₀ h]

private theorem norm_smul_normalized {V : Type} [NormedAddCommGroup V] [NormedSpace 𝕜 V] (x : V) :
    (‖x‖ : 𝕜) • normalized (𝕜 := 𝕜) x = x := by
  by_cases h : x = 0
  · simp [h, normalized]
  rw [normalized, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h)]
  simp

private theorem atomSum_surjective (hX : SectionNineHypotheses 𝕜 X) :
    Surjective (atomSum (𝕜 := 𝕜) (X := X)) := by
  intro T
  obtain ⟨f, y, hR⟩ := isCompactOperator_isNuclear hX
    (show IsCompactOperator (T : Operators 𝕜 X) from T.property)
  let j (i : ℕ) : Atom 𝕜 X := ⟨normalized (𝕜 := 𝕜) (f i), normalized (𝕜 := 𝕜) (y i),
    norm_normalized_le (𝕜 := 𝕜) (f i), norm_normalized_le (𝕜 := 𝕜) (y i), i⟩
  have hj : Injective j := fun _ _ h => congrArg Atom.index h
  let w (i : ℕ) : 𝕜 := (‖f i‖ * ‖y i‖ : ℝ)
  let d := extend j w (0 : Atom 𝕜 X → 𝕜)
  have hd (i : ℕ) : d (j i) = w i := hj.extend_apply ..
  have hd0 (i : Atom 𝕜 X) (hi : i ∉ range j) : d i = 0 := extend_apply' _ _ _ hi
  have hw (i : ℕ) : ‖w i‖ = ‖f i‖ * ‖y i‖ := by
    change ‖((‖f i‖ * ‖y i‖ : ℝ) : 𝕜)‖ = _
    rw [RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  have hnorm : Summable (fun i => ‖d i‖) := by
    apply (hj.summable_iff (fun i hi => by simp [hd0 i hi])).1
    apply hR.1.congr
    intro i
    change ‖f i‖ * ‖y i‖ = ‖d (j i)‖
    rw [hd, hw]
  let c : Coefficients 𝕜 X := ⟨d, memℓp_gen (by simpa using hnorm)⟩
  refine ⟨c, Subtype.ext ?_⟩
  change (∑' i, d i • atomMap i) = (T : Operators 𝕜 X)
  apply HasSum.tsum_eq
  apply (hj.hasSum_iff (fun i hi => by simp [hd0 i hi])).1
  apply hR.2.congr_fun
  intro i
  change d (j i) • atomMap (j i) = _
  rw [hd]
  have h : w i • atomMap (j i) = ((‖f i‖ : 𝕜) • normalized (𝕜 := 𝕜) (f i)).smulRight
      ((‖y i‖ : 𝕜) • normalized (𝕜 := 𝕜) (y i)) := by
    ext z
    change ((‖f i‖ * ‖y i‖ : ℝ) : 𝕜) •
        ((normalized (𝕜 := 𝕜) (f i)) z • normalized (𝕜 := 𝕜) (y i)) =
      ((‖f i‖ : 𝕜) * (normalized (𝕜 := 𝕜) (f i)) z) • ((‖y i‖ : 𝕜) • normalized (𝕜 := 𝕜) (y i))
    simp only [RCLike.ofReal_mul, smul_smul]
    congr 1
    ring
  simpa only [norm_smul_normalized] using h

private theorem atomSum_representation (c : Coefficients 𝕜 X) :
    ∃ (f : ℕ → Dual 𝕜 X) (y : ℕ → X), Represents (atomSum c : Operators 𝕜 X) f y ∧
      (∑' i, ‖f i‖ * ‖y i‖) ≤ ‖c‖ := by
  let C : Atom 𝕜 X → 𝕜 := (c ·)
  have hC : Summable C := (summable_norm_coefficients c).of_norm
  let I := support C
  have : Countable I := hC.countable_support
  obtain ⟨j, hj⟩ := exists_injective_nat I
  let f₀ (i : Atom 𝕜 X) := C i • i.functional
  let y₀ (i : Atom 𝕜 X) := i.vector
  let f := extend j (fun i : I => f₀ i) (0 : ℕ → Dual 𝕜 X)
  let y := extend j (fun i : I => y₀ i) (0 : ℕ → X)
  let cost (i : Atom 𝕜 X) := ‖f₀ i‖ * ‖y₀ i‖
  have hcost : Summable cost :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun i => cost_le i (C i)) (summable_norm_coefficients c)
  have hsrcCost : support cost ⊆ I := by
    intro i hi hci
    apply hi
    change ‖C i • i.functional‖ * ‖y₀ i‖ = 0
    rw [norm_smul, show C i = 0 from hci, norm_zero, zero_mul, zero_mul]
  have hsrcSum : support (fun i => C i • atomMap i) ⊆ I := by
    intro i hi hci
    exact hi (by simp [show C i = 0 from hci])
  have hc0 (n : ℕ) (hn : n ∉ range j) : f n = 0 := extend_apply' _ _ _ hn
  have hc1 (i : I) : f (j i) = f₀ i := hj.extend_apply ..
  have hc2 (i : I) : y (j i) = y₀ i := hj.extend_apply ..
  have hcost' : HasSum (fun n => ‖f n‖ * ‖y n‖) (∑' i, cost i) := by
    apply (hj.hasSum_iff (fun n hn => by simp [hc0 n hn])).1
    apply ((hasSum_subtype_iff_of_support_subset hsrcCost).2 hcost.hasSum).congr_fun
    intro i
    change ‖f (j i)‖ * ‖y (j i)‖ = cost i
    rw [hc1, hc2]
  have hsum : HasSum (fun n => (f n).smulRight (y n)) (atomSum c : Operators 𝕜 X) := by
    change HasSum (fun n => (f n).smulRight (y n)) (∑' i, c i • atomMap i)
    apply (hj.hasSum_iff (fun n hn => by simp [hc0 n hn])).1
    apply ((hasSum_subtype_iff_of_support_subset hsrcSum).2 (summable_weightedAtoms c).hasSum).congr_fun
    intro i
    change (f (j i)).smulRight (y (j i)) = C i • atomMap i
    rw [hc1, hc2, weightedAtom_eq]
  refine ⟨f, y, ⟨hcost'.summable, hsum⟩, ?_⟩
  rw [hcost'.tsum_eq, ← norm_coefficients]
  exact hcost.tsum_le_tsum (fun i => cost_le i (C i)) (summable_norm_coefficients c)

theorem uniform_nuclearBound_of_compact (hX : SectionNineHypotheses 𝕜 X) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : Operators 𝕜 X, IsCompactOperator T → NuclearBound T (C * ‖T‖) := by
  obtain ⟨C, hC, hSurj⟩ := ContinuousLinearMap.exists_preimage_norm_le
    (E := Coefficients 𝕜 X) (F := ↥(compactEndomorphisms 𝕜 X))
    (𝕜 := 𝕜) (𝕜' := 𝕜)
    (σ := RingHom.id 𝕜) (σ' := RingHom.id 𝕜) (atomSum (𝕜 := 𝕜) (X := X)) (atomSum_surjective hX)
  refine ⟨C, hC, fun T hT => ⟨mul_nonneg hC.le (norm_nonneg _), ?_⟩⟩
  obtain ⟨c, hc, hnorm⟩ := hSurj ⟨T, hT⟩
  obtain ⟨f, y, hR, hcost⟩ := atomSum_representation c
  rw [hc] at hR
  intro ε hε
  exact ⟨f, y, hR, (hcost.trans hnorm).trans_lt (lt_add_of_pos_right _ hε)⟩

theorem scalarCharacter_nuclearBound (hX : SectionNineHypotheses 𝕜 X) :
    ∃ χ : Operators 𝕜 X →ₐ[𝕜] 𝕜, IsScalarCharacter χ ∧
      ∃ C : ℝ, 0 < C ∧ ∀ T : Operators 𝕜 X,
        NuclearBound (T - χ T • ContinuousLinearMap.id 𝕜 X) (C * ‖T‖) := by
  obtain ⟨C, hC, hBound⟩ := uniform_nuclearBound_of_compact hX
  let χ := scalarCharacter hX
  have hId : ‖(1 : Operators 𝕜 X)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  refine ⟨χ, scalarCharacter_spec hX, 2 * C, by positivity, fun T => ?_⟩
  change NuclearBound (T - χ T • 1) (2 * C * ‖T‖)
  have hχ : ‖χ T‖ ≤ ‖T‖ := (AlgHom.norm_apply_le_self_mul_norm_one χ T).trans
    (mul_le_of_le_one_right (norm_nonneg _) hId)
  have hNorm : ‖T - χ T • (1 : Operators 𝕜 X)‖ ≤ 2 * ‖T‖ := calc
    _ ≤ ‖T‖ + ‖χ T • (1 : Operators 𝕜 X)‖ := norm_sub_le _ _
    _ ≤ ‖T‖ + ‖χ T‖ := by
      rw [norm_smul]
      gcongr
      exact mul_le_of_le_one_right (norm_nonneg _) hId
    _ ≤ 2 * ‖T‖ := by linarith
  obtain ⟨-, h⟩ := hBound (T - χ T • 1) (compact_sub_compactScalar hX T)
  refine ⟨by positivity, fun ε hε => ?_⟩
  obtain ⟨f, y, hR, hcost⟩ := h ε hε
  refine ⟨f, y, hR, hcost.trans_le (add_le_add ?_ le_rfl)⟩
  calc
    _ ≤ C * (2 * ‖T‖) := mul_le_mul_of_nonneg_left hNorm hC.le
    _ = _ := by ring

omit [CompleteSpace X] in
/-- A nuclear series admits the same terms with summable functional norms and null vectors. -/
theorem represents_rescale {T : Operators 𝕜 X} {f : ℕ → Dual 𝕜 X} {y : ℕ → X}
    (h : Represents T f y) :
    ∃ (F : ℕ → Dual 𝕜 X) (Y : ℕ → X), Summable (fun n => ‖F n‖) ∧ Tendsto Y atTop (𝓝 0) ∧
      (∀ n, (F n).smulRight (Y n) = (f n).smulRight (y n)) ∧ ∀ n, F n (Y n) = f n (y n) := by
  let w (n : ℕ) := ‖f n‖ * ‖y n‖
  let tail (n : ℕ) := (∑' i, w i) - ∑ i ∈ Finset.range n, w i
  let t (n : ℕ) := Real.sqrt (tail n)
  have hw (n : ℕ) : 0 ≤ w n := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have htail (n : ℕ) : 0 ≤ tail n := sub_nonneg.mpr (h.1.sum_le_tsum _ (fun i _ => hw i))
  have hstep (n : ℕ) : tail (n + 1) = tail n - w n := by
    simp only [tail, Finset.sum_range_succ]
    ring
  have htt (n : ℕ) : t n ^ 2 = tail n := Real.sq_sqrt (htail n)
  have ht_nonneg (n : ℕ) : 0 ≤ t n := Real.sqrt_nonneg _
  have htstep (n : ℕ) : t (n + 1) ≤ t n := Real.sqrt_le_sqrt (hstep n ▸ sub_le_self _ (hw n))
  have hlim : Tendsto t atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => ∑' i, w i) atTop (𝓝 (∑' i, w i)) := tendsto_const_nhds
    have hsum : HasSum w (∑' i, w i) := h.1.hasSum
    have ht' := (hconst.sub hsum.tendsto_sum_nat).sqrt
    simpa only [t, tail, sub_self, Real.sqrt_zero] using ht'
  have htel (n : ℕ) : ∑ i ∈ Finset.range n, (2 * (t i - t (i + 1))) = 2 * (t 0 - t n) := by
    induction n with
    | zero => simp
    | succ n hn => rw [Finset.sum_range_succ, hn]; ring
  have hcost (n : ℕ) : w n / t n ≤ 2 * (t n - t (n + 1)) := by
    by_cases hn : t n = 0
    · rw [hn, div_zero]
      linarith [ht_nonneg (n + 1), htstep n]
    · have hpos : 0 < t n := lt_of_le_of_ne (ht_nonneg n) (Ne.symm hn)
      apply (div_le_iff₀ hpos).2
      nlinarith [htt n, htt (n + 1), hstep n, sq_nonneg (t n - t (n + 1))]
  let F (n : ℕ) : Dual 𝕜 X := ((‖y n‖ / t n : ℝ) : 𝕜) • f n
  let Y (n : ℕ) : X := (t n : 𝕜) • normalized (𝕜 := 𝕜) (y n)
  have hnormF (n : ℕ) : ‖F n‖ = w n / t n := by
    change ‖((‖y n‖ / t n : ℝ) : 𝕜) • f n‖ = (‖f n‖ * ‖y n‖) / t n
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (div_nonneg (norm_nonneg _) (ht_nonneg n))]
    ring
  have hnormY (n : ℕ) : ‖Y n‖ ≤ t n := by
    change ‖(t n : 𝕜) • normalized (𝕜 := 𝕜) (y n)‖ ≤ t n
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (ht_nonneg n)]
    exact mul_le_of_le_one_right (ht_nonneg n) (norm_normalized_le (𝕜 := 𝕜) (y n))
  refine ⟨F, Y, ?_, squeeze_zero_norm hnormY hlim, ?_, ?_⟩
  · apply summable_of_sum_range_le (fun _ => norm_nonneg _) (c := 2 * t 0)
    intro n
    calc
      _ ≤ ∑ i ∈ Finset.range n, 2 * (t i - t (i + 1)) := Finset.sum_le_sum fun i _ =>
        (hnormF i).trans_le (hcost i)
      _ = _ := htel n
      _ ≤ _ := by linarith [ht_nonneg n]
  · intro n
    by_cases ht : t n = 0
    · have hz : w n = 0 := by nlinarith [htt n, hstep n, htail (n + 1), hw n]
      have hz' : f n = 0 ∨ y n = 0 := by
        simpa only [w, mul_eq_zero, norm_eq_zero] using hz
      rcases hz' with hf | hy
      · simp [F, Y, ht, hf]
      · simp [F, Y, ht, hy]
    · have hmul : (((‖y n‖ / t n : ℝ) : 𝕜) * (t n : 𝕜)) = (‖y n‖ : 𝕜) := by
        rw [← RCLike.ofReal_mul, div_mul_cancel₀ _ ht]
      ext z
      change (↑(‖y n‖ / t n : ℝ) * f n z) • ((t n : 𝕜) • normalized (𝕜 := 𝕜) (y n)) = f n z • y n
      rw [smul_smul, mul_right_comm, hmul, mul_comm, ← smul_smul, norm_smul_normalized]
  · intro n
    by_cases ht : t n = 0
    · have hz : w n = 0 := by nlinarith [htt n, hstep n, htail (n + 1), hw n]
      have hz' : f n = 0 ∨ y n = 0 := by
        simpa only [w, mul_eq_zero, norm_eq_zero] using hz
      rcases hz' with hf | hy
      · simp [F, Y, ht, hf]
      · simp [F, Y, ht, hy]
    · have hmul : (((‖y n‖ / t n : ℝ) : 𝕜) * (t n : 𝕜)) = (‖y n‖ : 𝕜) := by
        rw [← RCLike.ofReal_mul, div_mul_cancel₀ _ ht]
      change ((‖y n‖ / t n : ℝ) : 𝕜) * f n ((t n : 𝕜) • normalized (𝕜 := 𝕜) (y n)) = _
      rw [map_smul, smul_eq_mul, ← mul_assoc, hmul, ← smul_eq_mul, ← map_smul, norm_smul_normalized]

end ScalarPlusNuclear.Proofs
