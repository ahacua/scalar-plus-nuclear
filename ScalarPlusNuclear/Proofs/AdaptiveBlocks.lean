import ScalarPlusNuclear.Construction
import Mathlib.Tactic

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal

namespace ScalarPlusNuclear.Proofs

/-- The recursive construction retains the Kashin bound on the R summand. -/
def BlockInvariant (κ : ℝ) {d : ℕ} (b : ACBlock d) : Prop :=
  b.admissible κ ∧ ∀ z ∈ b.R, κ * Real.sqrt (meanPair z z) ≤ meanL1 z

def RowError {d : ℕ} (b : ACBlock d) (j : ℕ) : Prop :=
  ∀ (φ : Hilb ℝ d → ℝ) (L : ℝ≥0), LipschitzWith L φ →
    (∀ (a : ℝ), 0 ≤ a → ∀ x, φ (a • x) = a * φ x) →
      |b.rowAverage φ - ∫ x, φ x ∂(stdGaussian (Hilb ℝ d))| ≤
        (L : ℝ) * (1 / 2 : ℝ) ^ j

/-- The finite-dimensional existence claim needed at one step of the strategy. -/
def OneBlockExistence (κ M : ℝ) : Prop :=
  ∀ (past : List ℕ) (previous : ∀ i : Fin past.length, ACBlock past[i.val]),
    (∀ i, BlockInvariant κ (previous i)) →
    ∀ d : ℕ, 0 < d →
      ∃ b : ACBlock d, BlockInvariant κ b ∧
        (∀ i, ACBlock.extension b.S (previous i).R M ∧
          ACBlock.extension b.V (previous i).V M) ∧ RowError b past.length

private def PositiveRequest (past : List ℕ) (d : ℕ) : Prop :=
  (∀ n ∈ past, 0 < n) ∧ 0 < d

private def emptyBlock (d : ℕ) : ACBlock d where
  N := 1
  positive := Nat.one_pos
  W := ⊥
  R := ⊥
  I := 0

private theorem previous_positive {past : List ℕ} {d : ℕ}
    (h : PositiveRequest past d) (i : Fin past.length) :
    PositiveRequest (past.take i) past[i.val] :=
  ⟨fun n hn => h.1 n (List.mem_of_mem_take hn), h.1 _ (List.getElem_mem i.isLt)⟩

private noncomputable def adaptiveBlock {κ M : ℝ} (H : OneBlockExistence κ M)
    (past : List ℕ) (d : ℕ) : {b : ACBlock d // PositiveRequest past d → BlockInvariant κ b} :=
  if h : PositiveRequest past d then
    let previous (i : Fin past.length) :=
      adaptiveBlock H (past.take i) past[i.val]
    let e := H past (fun i => (previous i).val)
      (fun i => (previous i).property (previous_positive h i)) d h.2
    ⟨Classical.choose e, fun _ => (Classical.choose_spec e).1⟩
  else ⟨emptyBlock d, fun h' => (h h').elim⟩
termination_by past.length
decreasing_by simp [List.length_take]

private theorem adaptiveBlock_spec {κ M : ℝ} (H : OneBlockExistence κ M)
    (past : List ℕ) (d : ℕ) (h : PositiveRequest past d) :
    let b := (adaptiveBlock H past d).val
    (∀ i : Fin past.length,
      let previous := (adaptiveBlock H (past.take i) past[i.val]).val
      ACBlock.extension b.S previous.R M ∧ ACBlock.extension b.V previous.V M) ∧
    RowError b past.length := by
  let previous (i : Fin past.length) := adaptiveBlock H (past.take i) past[i.val]
  let e := H past (fun i => (previous i).val)
    (fun i => (previous i).property (previous_positive h i)) d h.2
  have heq : (adaptiveBlock H past d).val = Classical.choose e := by
    rw [adaptiveBlock]
    simp only [dite_eq_left h]
  dsimp only
  rw [heq]
  exact (Classical.choose_spec e).2

private theorem take_history (dim : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) :
    (((List.range j).map dim).take i) = (List.range i).map dim := by
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

private theorem extension_congr {M : ℝ} {chooseBlock : List ℕ → (d : ℕ) → ACBlock d}
    {h₁ h₂ : List ℕ} {d e d' : ℕ} (hh : h₁ = h₂) (hd : d = e) (b : ACBlock d') :
    (ACBlock.extension b.S (chooseBlock h₁ d).R M ∧
      ACBlock.extension b.V (chooseBlock h₁ d).V M) →
    (ACBlock.extension b.S (chooseBlock h₂ e).R M ∧
      ACBlock.extension b.V (chooseBlock h₂ e).V M) := by
  subst h₂
  subst e
  exact id

theorem lemma21_of_oneBlockExistence {κ M : ℝ} (hκ : 0 < κ) (hM : 1 ≤ M)
    (H : OneBlockExistence κ M) : ScalarPlusNuclear.Lemma21 := by
  let chooseBlock := fun past d => (adaptiveBlock H past d).val
  refine ⟨κ, M, hκ, hM, chooseBlock, ?_⟩
  intro dim hdim
  let past := fun j => (List.range j).map dim
  have hpos (j : ℕ) : PositiveRequest (past j) (dim j) := by
    refine ⟨fun n hn => ?_, hdim j⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hn
    exact hdim i
  refine ⟨fun j => ((adaptiveBlock H (past j) (dim j)).property (hpos j)).1, ?_, ?_⟩
  · intro i j hij
    let L := past j
    have hi : i < L.length := by simpa [L, past] using hij
    have hspec := (adaptiveBlock_spec H L (dim j) (hpos j)).1 ⟨i, hi⟩
    have hp : L.take i = past i := take_history dim hij.le
    have he : L[i] = dim i := by simp [L, past]
    change ACBlock.extension (chooseBlock L (dim j)).S
        (chooseBlock (L.take i) L[i]).R M ∧
      ACBlock.extension (chooseBlock L (dim j)).V
        (chooseBlock (L.take i) L[i]).V M at hspec
    exact extension_congr (chooseBlock := chooseBlock) hp he _ hspec
  · intro d u hu hd φ hφ hom
    obtain ⟨C, hC⟩ := hφ
    have herror (j : ℕ) : RowError (chooseBlock (past j) (dim j)) j := by
      simpa only [past, List.length_map, List.length_range] using
        (adaptiveBlock_spec H (past j) (dim j) (hpos j)).2
    have hrow (j : ℕ) :
        |(cast (congrArg ACBlock (hd j)) (chooseBlock (past (u j)) (dim (u j)))).rowAverage φ -
          ∫ x, φ x ∂(stdGaussian (Hilb ℝ d))| ≤ (C : ℝ) * (1 / 2 : ℝ) ^ (u j) := by
      have hcast : RowError (cast (congrArg ACBlock (hd j))
          (chooseBlock (past (u j)) (dim (u j)))) (u j) := by
        cases hd j
        exact herror (u j)
      exact hcast φ C hC hom
    have hlimit : Tendsto (fun j => (C : ℝ) * (1 / 2 : ℝ) ^ (u j)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
          (by norm_num : (1 / 2 : ℝ) < 1)).comp hu.tendsto_atTop).const_mul (C : ℝ)
    have hlim := squeeze_zero (fun j => abs_nonneg _) hrow hlimit
    exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using hlim)

end ScalarPlusNuclear.Proofs
