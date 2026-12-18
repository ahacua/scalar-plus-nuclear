import ScalarPlusNuclear.Proofs.MatrixRowExtension
import ScalarPlusNuclear.Proofs.MatrixEuclideanOperators
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {n m : ℕ}

def euclideanSubmodule (V : Submodule ℝ (Coordinates n)) : Submodule ℝ (Hilb ℝ n) :=
  V.map (WithLp.linearEquiv 2 ℝ (Coordinates n)).symm.toLinearMap

@[simp] theorem mem_euclideanSubmodule (V : Submodule ℝ (Coordinates n)) (x : Hilb ℝ n) :
    x ∈ euclideanSubmodule V ↔ x.ofLp ∈ V := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨x.ofLp, hx, rfl⟩

theorem matrixColumnLift_val (U : Submodule ℝ (Coordinates n))
    (V : Submodule ℝ (Coordinates m)) (u : Fin m → U) (i : Fin n) (v : V) :
    (matrixColumnLift U V u).val i v = ∑ j, (u j).val i * v.val j := by
  rw [matrixColumnLift_apply]
  change ((operatorTables U V).subtype (∑ j, operatorTable U (u j) (coordEval V j))) i v = _
  simp only [map_sum, Finset.sum_apply, sum_apply]
  rfl

theorem dual_coordinates_norming_extension (V : Submodule ℝ (Coordinates m)) (f : Dual ℝ V) :
    ∃ a : Coordinates m, (∀ v : V, (∑ j, a j * v.val j) = f v) ∧ ∑ j, |a j| ≤ ‖f‖ := by
  classical
  obtain ⟨g, hg, hnorm⟩ := exists_extension_norm_eq V f
  let a (j : Fin m) := g (Pi.single j (1 : ℝ))
  have hsum (x : Coordinates m) : g x = ∑ j, a j * x j := by
    have hx : (∑ j : Fin m, x j • Pi.single j (1 : ℝ)) = x := by
      funext j
      simp [Pi.single_apply, Finset.sum_apply, Pi.smul_apply]
    nth_rw 1 [← hx]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨a, fun v => (hsum _).symm.trans (hg v), ?_⟩
  let x : Coordinates m := fun j => if 0 ≤ a j then 1 else -1
  have hx : ‖x‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    by_cases hj : 0 ≤ a j <;> simp [x, hj]
  have h : (∑ j, |a j|) = g x := by
    rw [hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : 0 ≤ a j <;> simp [x, hj, abs_of_nonneg, abs_of_neg (not_le.mp hj)]
  rw [h]
  exact ((le_abs_self _).trans (g.le_opNorm x)).trans
    (((mul_le_mul_of_nonneg_left hx (norm_nonneg g)).trans_eq (mul_one _)).trans_eq hnorm)

theorem realInner_coord_sum (x y : Hilb ℝ m) :
    ⟪x, y⟫_ℝ = ∑ j, x j * y j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

def matrixFromColumns {U : Submodule ℝ (Coordinates n)} (u : Fin m → U) : EuclideanMatrix n m :=
  WithLp.toLp 2 (fun p => (u p.2).val p.1)

/-- Choose a row correction in the orthogonal complement of the target
subspace whose row errors have total absolute sum bounded by the table norm. -/
theorem exists_norming_matrix_rows (U : Submodule ℝ (Coordinates n))
    (V : Submodule ℝ (Coordinates m)) (z : operatorTables U V)
    (u : Fin m → U) (hu : matrixColumnLift U V u = z) :
    ∃ Y : EuclideanMatrix n m,
      (∀ i, euclideanRow Y i ∈ (euclideanSubmodule V)ᗮ) ∧
      (∀ i : Fin n, (∑ j : Fin m, |matrixFromColumns u (i,j) - Y (i,j)|) ≤ ‖z.val i‖) := by
  choose a had hacost using fun i : Fin n => dual_coordinates_norming_extension V (z.val i)
  let Y : EuclideanMatrix n m := WithLp.toLp 2 (fun p => (u p.2).val p.1 - a p.1 p.2)
  refine ⟨Y, ?_, ?_⟩
  · intro i
    apply (Submodule.mem_orthogonal _ _).mpr
    intro x hx
    let v : V := ⟨x.ofLp, (mem_euclideanSubmodule V x).mp hx⟩
    rw [realInner_coord_sum]
    change (∑ j, v.val j * ((u j).val i - a i j)) = 0
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    simp only [mul_comm (v.val _)]
    rw [← matrixColumnLift_val U V u i v, hu, had i v]
  · intro i
    change (∑ j, |(u j).val i - ((u j).val i - a i j)|) ≤ ‖z.val i‖
    simp only [sub_sub_cancel]
    exact hacost i

theorem matrixColumnLift_norm_row (U : Submodule ℝ (Coordinates n))
    (V : Submodule ℝ (Coordinates m)) (u : Fin m → U) (i : Fin n) :
    ‖(matrixColumnLift U V u).val i‖ ≤ ∑ j, |matrixFromColumns u (i,j)| := by
  have he : (matrixColumnLift U V u).val i = ∑ j, (u j).val i • coordEval V j := by
    ext v
    rw [matrixColumnLift_val]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    rfl
  rw [he]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (coordEval_norm_le_one V j)

def matrixToColumns (U : Submodule ℝ (Coordinates n)) (A : EuclideanMatrix n m)
    (h : ∀ j, euclideanColumn A j ∈ euclideanSubmodule U) : Fin m → U :=
  fun j => ⟨(euclideanColumn A j).ofLp, (mem_euclideanSubmodule U _).mp (h j)⟩

theorem matrixToColumns_matrixFromColumns (U : Submodule ℝ (Coordinates n))
    (A : EuclideanMatrix n m) (h : ∀ j, euclideanColumn A j ∈ euclideanSubmodule U) :
    matrixFromColumns (matrixToColumns U A h) = A := rfl

theorem matrixColumnLift_eq_of_row_difference (U : Submodule ℝ (Coordinates n))
    (V : Submodule ℝ (Coordinates m)) (u v : Fin m → U)
    (h : ∀ i, euclideanRow (matrixFromColumns u - matrixFromColumns v) i ∈ (euclideanSubmodule V)ᗮ) :
    matrixColumnLift U V u = matrixColumnLift U V v := by
  apply Subtype.ext
  funext i
  ext z
  rw [matrixColumnLift_val, matrixColumnLift_val, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hz : WithLp.toLp 2 z.val ∈ euclideanSubmodule V := (mem_euclideanSubmodule V _).mpr z.prop
  have hs := (Submodule.mem_orthogonal _ _).mp (h i) _ hz
  rw [realInner_coord_sum] at hs
  change ∑ j, z.val j * ((u j).val i - (v j).val i) = 0 at hs
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hs
  ring

end ScalarPlusNuclear.Proofs
