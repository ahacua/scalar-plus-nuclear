import ScalarPlusNuclear.Proofs.HilbertTrace
import Mathlib.Analysis.MeanInequalities

noncomputable section

open scoped InnerProductSpace
open Finset

namespace ScalarPlusNuclear.Proofs

theorem sum_rpow_norm_products_le {ι : Type*} [Fintype ι] {r : ℕ} (hr : 0 < r)
    (a : Fin r → ι → ℂ) (C : ℝ) (hC : ∀ j, ∑ i, ‖a j i‖ ^ 2 ≤ C) :
    (∑ i, ‖∏ j, a j i‖ ^ (2 / (r : ℝ))) ≤ C := by
  have hpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hweight : ∑ _ : Fin r, 1 / (r : ℝ) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
    exact mul_inv_cancel₀ hpos.ne'
  calc
    _ ≤ ∑ i, ∑ j : Fin r, (1 / (r : ℝ)) * ‖a j i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have he (j : Fin r) : ‖a j i‖ ^ (2 / (r : ℝ)) = (‖a j i‖ ^ 2) ^ (1 / (r : ℝ)) := by
        rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
        congr 1
        ring
      rw [norm_prod, ← Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _)]; simp only [he]
      exact Real.geom_mean_le_arith_mean_weighted univ (fun _ => 1 / (r : ℝ))
        (fun j => ‖a j i‖ ^ 2) (fun _ _ => by positivity) hweight (fun _ _ => sq_nonneg _)
    _ = ∑ j : Fin r, (1 / (r : ℝ)) * (∑ i, ‖a j i‖ ^ 2) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ _ : Fin r, (1 / (r : ℝ)) * C :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hC j) (by positivity)
    _ = C := by rw [← Finset.sum_mul, hweight, one_mul]

variable {𝕜 E F ι κ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

theorem hilbertSchmidt_sq_sum_eq {ι' : Type*} (b : HilbertBasis ι 𝕜 E) (b' : HilbertBasis ι' 𝕜 E)
    (c : HilbertBasis κ 𝕜 F) (A : E →L[𝕜] F) (hA : Summable fun i => ‖A (b i)‖ ^ 2) :
    (∑' i, ‖A (b i)‖ ^ 2) = ∑' i, ‖A (b' i)‖ ^ 2 := by
  have h := hilbertSchmidt_diagonal_trace_basis_independent b b' c A.adjoint A
    (hilbertSchmidt_adjoint_summable b c A hA) hA
  have he (x : E) : ⟪x, A.adjoint (A x)⟫_𝕜 = RCLike.ofReal (‖A x‖ ^ 2) := by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  simp only [he] at h
  let f : ℝ →L[ℝ] 𝕜 := RCLike.ofRealCLM
  have h₁ := f.hasSum hA.hasSum
  have h₂ := f.hasSum (hilbertSchmidt_summable_of_basis b b' c A hA).hasSum
  change HasSum (fun i => RCLike.ofReal (‖A (b i)‖ ^ 2))
    (RCLike.ofReal (∑' i, ‖A (b i)‖ ^ 2) : 𝕜) at h₁
  change HasSum (fun i => RCLike.ofReal (‖A (b' i)‖ ^ 2))
    (RCLike.ofReal (∑' i, ‖A (b' i)‖ ^ 2) : 𝕜) at h₂
  rw [h₁.tsum_eq, h₂.tsum_eq] at h
  exact RCLike.ofReal_injective h

theorem hilbertSchmidt_sq_sum_le_of_orthonormal {J : Type*} [Fintype J]
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (A : E →L[𝕜] F)
    (hA : Summable fun i => ‖A (b i)‖ ^ 2) {u : J → E} (hu : Orthonormal 𝕜 u) :
    (∑ j, ‖A (u j)‖ ^ 2) ≤ ∑' i, ‖A (b i)‖ ^ 2 := by
  classical
  have hu_injective : Function.Injective u := hu.linearIndependent.injective
  let e := Equiv.ofInjective u hu_injective
  have hOr : Orthonormal 𝕜 ((↑) : Set.range u → E) := by
    have he : u ∘ e.symm = ((↑) : Set.range u → E) := by
      funext x
      exact congrArg Subtype.val (e.apply_symm_apply x)
    rw [← he]
    exact hu.comp _ e.symm.injective
  obtain ⟨W, d, huW, hd⟩ := hOr.exists_hilbertBasis_extension
  let g : J ↪ W := ⟨fun j => ⟨u j, huW (Set.mem_range_self j)⟩,
    fun _ _ h => hu_injective (congrArg Subtype.val h)⟩
  have hg (j : J) : d (g j) = u j := congrFun hd (g j)
  calc
    _ = ∑ w ∈ univ.map g, ‖A (d w)‖ ^ 2 := by rw [Finset.sum_map]; simp only [hg]
    _ ≤ ∑' w, ‖A (d w)‖ ^ 2 :=
      (hilbertSchmidt_summable_of_basis b d c A hA).sum_le_tsum _ (fun _ _ => sq_nonneg _)
    _ = _ := (hilbertSchmidt_sq_sum_eq b d c A hA).symm

end ScalarPlusNuclear.Proofs
