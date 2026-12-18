import ScalarPlusNuclear.Proofs.Nuclear
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Normed.Operator.Mul

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {𝕜 E F ι : Type} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

theorem hilbertSchmidt_isApproximable (b : HilbertBasis ι 𝕜 E) (A : E →L[𝕜] F)
    (hA : Summable fun i => ‖A (b i)‖ ^ 2) : IsApproximable A := by
  classical
  let H := lp (fun _ : ι => 𝕜) 2
  let K := lp (fun _ : ι => F) 2
  let R : E →L[𝕜] H := b.repr.toContinuousLinearEquiv.toContinuousLinearMap
  let B : H →L[𝕜] K →L[𝕜] F := lp.dualPairing 2 2 (fun _ => ContinuousLinearMap.lsmul 𝕜 𝕜)
    (K := 1) (fun _ => by simpa using ContinuousLinearMap.opNorm_lsmul_le (𝕜 := 𝕜) (R := 𝕜) (E := F))
  let C : K →L[𝕜] (E →L[𝕜] F) := ((ContinuousLinearMap.compL 𝕜 E H F).flip R).comp B.flip
  have hEval (v : K) (x : E) : C v x = ∑' i, b.repr x i • v i := rfl
  let y : K := ⟨fun i => A (b i), memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hA)⟩
  have hEq : C y = A := by
    apply ContinuousLinearMap.ext
    intro x
    rw [hEval]
    simpa only [map_smul] using (A.hasSum (b.hasSum_repr x)).tsum_eq
  have hSingle (i : ι) : C (lp.single 2 i (A (b i))) = (innerSL 𝕜 (b i)).smulRight (A (b i)) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [hEval, tsum_eq_single i]
    · simp [lp.single_apply, b.repr_apply_apply, innerSL_apply_apply]
    · intro j hj
      simp [lp.single_apply, Pi.single_eq_of_ne hj]
  have hsum := C.hasSum (lp.hasSum_single ENNReal.ofNat_ne_top y)
  change HasSum (fun i => C (lp.single 2 i (A (b i)))) (C y) at hsum
  simp only [hSingle, hEq] at hsum
  exact mem_closure_of_tendsto hsum (Eventually.of_forall fun s =>
    isFiniteRank_sum_smulRight s (fun i => innerSL 𝕜 (b i)) (fun i => A (b i)))

theorem hilbertSchmidt_isCompactOperator (b : HilbertBasis ι 𝕜 E) (A : E →L[𝕜] F)
    (hA : Summable fun i => ‖A (b i)‖ ^ 2) : IsCompactOperator A :=
  isApproximable_isCompactOperator (hilbertSchmidt_isApproximable b A hA)

end ScalarPlusNuclear.Proofs
