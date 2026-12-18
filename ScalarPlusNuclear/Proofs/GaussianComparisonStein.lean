import ScalarPlusNuclear.Proofs.GaussianIntegrationByParts
import ScalarPlusNuclear.Proofs.GaussianComparisonWeights

noncomputable section

open MeasureTheory ProbabilityTheory

namespace ScalarPlusNuclear.Proofs

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- A finite family of affine functionals of independent Gaussian coordinates. -/
def gaussianAffineFamily {n : ℕ} (a : ι → Fin n → ℝ) (m : ι → ℝ)
    (z : Fin n → ℝ) (i : ι) : ℝ :=
  m i + ∑ l, a i l * z l

omit [Fintype ι] [Nonempty ι] in
theorem continuous_gaussianAffineFamily {n : ℕ} (a : ι → Fin n → ℝ) (m : ι → ℝ) :
    Continuous (gaussianAffineFamily a m) := by
  refine continuous_pi fun i => continuous_const.add ?_
  exact continuous_finsetSum Finset.univ fun l _ => continuous_const.mul (continuous_apply l)

theorem integrable_gaussianPi_coordinate {n : ℕ} (l : Fin n) :
    Integrable (fun z : Fin n → ℝ => z l) (Measure.pi fun _ => gaussianReal 0 1) :=
  (measurePreserving_eval (μ := fun _ : Fin n => gaussianReal 0 1) l).integrable_comp_of_integrable
    (memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ := 0) (v := 1) 1))

theorem gaussianComparisonWeight_coordinate_integral {n : ℕ}
    (a : ι → Fin (n + 1) → ℝ) (m : ι → ℝ) (β : ℝ) (i : ι) (l : Fin (n + 1)) :
    let w (z : Fin (n + 1) → ℝ) (j : ι) := gaussianComparisonWeight β (gaussianAffineFamily a m z) j
    let P := Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)
    (∫ z, z l * w z i ∂P) = ∫ z, β * w z i * (a i l - ∑ j, w z j * a j l) ∂P := by
  intro w P
  have hwcont (j : ι) : Continuous (fun z => w z j) :=
    (continuous_gaussianComparisonWeight β j).comp (continuous_gaussianAffineFamily a m)
  have hwnorm (z : Fin (n + 1) → ℝ) (j : ι) : ‖w z j‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (gaussianComparisonWeight_nonneg β _ j)]
    exact gaussianComparisonWeight_le_one β _ j
  have hderiv (z : Fin n → ℝ) (x : ℝ) (j : ι) :
      HasDerivAt (fun s => gaussianAffineFamily a m (l.insertNth s z) j) (a j l) x := by
    have heq (s : ℝ) : gaussianAffineFamily a m (l.insertNth s z) j =
        a j l * s + (m j + ∑ k : Fin n, a j (l.succAbove k) * z k) := by
      simp only [gaussianAffineFamily]
      rw [Fin.sum_univ_succAbove _ l]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      ring
    simp_rw [heq]
    simpa using (((hasDerivAt_id x).const_mul (a j l)).add_const
      (m j + ∑ k : Fin n, a j (l.succAbove k) * z k))
  refine gaussianPi_integral_coordinate_mul_eq_integral_deriv l
    (C' := ‖β‖ * (‖a i l‖ + ∑ j, ‖a j l‖)) (hwcont i).measurable
    ?_ (fun z => hwnorm z i) ?_ (fun z x => hasDerivAt_gaussianComparisonWeight (hderiv z x) i)
  · exact ((continuous_const.mul (hwcont i)).mul (continuous_const.sub
      (continuous_finsetSum Finset.univ fun j _ => (hwcont j).mul continuous_const))).measurable
  · intro z
    have hs : ‖∑ j, w z j * a j l‖ ≤ ∑ j, ‖a j l‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hwnorm z j)
    calc
      ‖β * w z i * (a i l - ∑ j, w z j * a j l)‖
          ≤ ‖β * w z i‖ * (‖a i l‖ + ∑ j, ‖a j l‖) := by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_right hs _))
              (norm_nonneg _)
      _ ≤ ‖β‖ * (‖a i l‖ + ∑ j, ‖a j l‖) := by
        rw [norm_mul]
        gcongr
        exact mul_le_of_le_one_right (norm_nonneg _) (hwnorm z i)

/-- Integration of a weighted Gaussian linear functional gives the corresponding
weighted contraction of the coefficients. -/
theorem gaussianComparisonWeight_integral {n : ℕ}
    (a b : ι → Fin (n + 1) → ℝ) (m : ι → ℝ) (β : ℝ) :
    let w (z : Fin (n + 1) → ℝ) (j : ι) := gaussianComparisonWeight β (gaussianAffineFamily a m z) j
    let A (i j : ι) := ∑ l, b i l * a j l
    let P := Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)
    (∫ z, ∑ i, w z i * (∑ l, b i l * z l) ∂P) =
      ∫ z, β * ∑ i, w z i * (A i i - ∑ j, w z j * A i j) ∂P := by
  intro w A P
  have hwcont (j : ι) : Continuous (fun z => w z j) :=
    (continuous_gaussianComparisonWeight β j).comp (continuous_gaussianAffineFamily a m)
  have hwnorm (z : Fin (n + 1) → ℝ) (j : ι) : ‖w z j‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (gaussianComparisonWeight_nonneg β _ j)]
    exact gaussianComparisonWeight_le_one β _ j
  have hwint (i : ι) : Integrable (fun z => w z i) P :=
    (integrable_const 1).mono' (hwcont i).aestronglyMeasurable (ae_of_all _ fun z => hwnorm z i)
  let u (i : ι) (l : Fin (n + 1)) (z : Fin (n + 1) → ℝ) := z l * w z i
  let v (i : ι) (l : Fin (n + 1)) (z : Fin (n + 1) → ℝ) :=
    β * w z i * (a i l - ∑ j, w z j * a j l)
  have hu (i : ι) (l : Fin (n + 1)) : Integrable (u i l) P :=
    (integrable_gaussianPi_coordinate l).mul_bdd (hwcont i).aestronglyMeasurable
      (ae_of_all _ fun z => hwnorm z i)
  have hv (i : ι) (l : Fin (n + 1)) : Integrable (v i l) P := by
    have hi := (integrable_const (a i l)).sub
      (integrable_finsetSum Finset.univ fun j _ => (hwint j).mul_const (a j l))
    have hm : AEStronglyMeasurable (fun z => β * w z i) P :=
      (continuous_const.mul (hwcont i)).aestronglyMeasurable
    exact hi.bdd_mul hm (ae_of_all _ fun z => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hwnorm z i))
  have heq (i : ι) (l : Fin (n + 1)) : (∫ z, u i l z ∂P) = ∫ z, v i l z ∂P :=
    gaussianComparisonWeight_coordinate_integral a m β i l
  have hleft (z : Fin (n + 1) → ℝ) :
      ∑ i, w z i * (∑ l, b i l * z l) = ∑ i, ∑ l, b i l * u i l z := by
    simp only [u, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  have hright (z : Fin (n + 1) → ℝ) :
      β * ∑ i, w z i * (A i i - ∑ j, w z j * A i j) = ∑ i, ∑ l, b i l * v i l z := by
    simp only [A, v, Finset.mul_sum, mul_sub]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (f := fun j l => β * (w z i * (w z j * (b i l * a j l))))]
    rw [Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by ring
    · exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hleft, hright]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun l _ => (hu i l).const_mul _)),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun l _ => (hv i l).const_mul _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun l _ => (hu i l).const_mul _),
    integral_finsetSum _ (fun l _ => (hv i l).const_mul _)]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [integral_const_mul, heq]

theorem gaussianComparisonWeight_integral_nonneg {n : ℕ}
    (a b : ι → Fin (n + 1) → ℝ) (m : ι → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (hinc : ∀ i j, 0 ≤ ∑ l, (b i l - b j l) * (a i l - a j l)) :
    0 ≤ ∫ z, ∑ i, gaussianComparisonWeight β (gaussianAffineFamily a m z) i *
        (∑ l, b i l * z l) ∂Measure.pi (fun _ => gaussianReal 0 1) := by
  rw [gaussianComparisonWeight_integral a b m β]
  apply integral_nonneg
  intro z
  let w (i : ι) := gaussianComparisonWeight β (gaussianAffineFamily a m z) i
  let A (i j : ι) := ∑ l, b i l * a j l
  change 0 ≤ β * ∑ i, w i * (A i i - ∑ j, w j * A i j)
  rw [gaussianComparison_covariance_contraction_sym w (sum_gaussianComparisonWeight _ _) A]
  refine mul_nonneg hβ (div_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (gaussianComparisonWeight_nonneg _ _ _)
      (gaussianComparisonWeight_nonneg _ _ _)) ?_) (by norm_num))
  have heq (i j : ι) : A i i + A j j - A i j - A j i =
      ∑ l, (b i l - b j l) * (a i l - a j l) := by
    simp only [A, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [heq]
  exact hinc i j

end ScalarPlusNuclear.Proofs
