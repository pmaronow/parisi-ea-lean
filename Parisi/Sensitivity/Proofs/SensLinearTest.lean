module
public import Parisi.Sensitivity.Statements.Path

namespace Parisi.Sensitivity.Proofs

open Parisi.Local

private lemma sqNorm_nonneg_aux {I : Type} [Fintype I] (x : I → ℝ) : 0 ≤ sqNorm x := by
  unfold sqNorm
  exact Finset.sum_nonneg fun i _ => sq_nonneg (x i)

private lemma lin_sub_aux {I : Type} [Fintype I] (w x y : I → ℝ) :
    lin w x - lin w y = lin w (x - y) := by
  unfold lin
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply]
  ring

private lemma lin_continuous_aux {I : Type} [Fintype I] (w : I → ℝ) :
    Continuous (lin w) := by
  unfold lin
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

private lemma lin_zero_aux {I : Type} [Fintype I] (w : I → ℝ) : lin w 0 = 0 := by
  unfold lin
  simp

private lemma lin_lip_aux {I : Type} [Fintype I] (w : I → ℝ) :
    lip (Real.sqrt (sqNorm w)) (lin w) := by
  unfold lip
  intro x y
  rw [lin_sub_aux, Real.sq_sqrt (sqNorm_nonneg_aux w)]
  unfold lin sqNorm
  exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I) w (x - y)

public theorem SensLinearTest : Parisi.SensLinearTestStatement := by
  unfold Parisi.SensLinearTestStatement
  intro V _ _ w
  unfold SensTest
  exact ⟨Real.sqrt_nonneg _, lin_continuous_aux w, lin_zero_aux w, lin_lip_aux w⟩

end Parisi.Sensitivity.Proofs
