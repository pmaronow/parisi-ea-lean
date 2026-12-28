module
public import Parisi.SingleTransfer.Statements.Smoothing

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

private theorem stSmDual_lin_le {I : Type} [Fintype I] (x y : I → ℝ) :
    |Parisi.Local.lin x y| ≤ ‖x‖ * ∑ i, |y i| := by
  unfold Parisi.Local.lin
  calc |∑ i, x i * y i| ≤ ∑ i, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |x i| * |y i| := by simp only [abs_mul]
    _ ≤ ∑ i, ‖x‖ * |y i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hx : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
        rw [Real.norm_eq_abs] at hx
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    _ = ‖x‖ * ∑ i, |y i| := by rw [Finset.mul_sum]

private theorem stSmDual_apply {I : Type} [Fintype I] (y x : I → ℝ) :
    Parisi.ST.Sm.dual y x = Parisi.Local.lin x y := by
  unfold Parisi.ST.Sm.dual Parisi.Local.lin
  rw [sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]

private theorem stSmDual_continuous (I : Type) [Fintype I] :
    Continuous (Parisi.ST.Sm.dual (I := I)) := by
  unfold Parisi.ST.Sm.dual
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

private theorem stSmDual_norm_le {I : Type} [Fintype I] (y : I → ℝ) :
    ‖Parisi.ST.Sm.dual y‖ ≤ ∑ i, |y i| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => abs_nonneg _) ?_
  intro x
  rw [Real.norm_eq_abs, stSmDual_apply, mul_comm (∑ i, |y i|) ‖x‖]
  exact stSmDual_lin_le x y

public theorem StSmDual : Parisi.StSmDualStatement := by
  unfold Parisi.StSmDualStatement Parisi.ST.Sm.DualFacts
  intro I _
  exact ⟨stSmDual_continuous I,
    fun y x => stSmDual_apply y x,
    fun y => stSmDual_norm_le y,
    fun x y => stSmDual_lin_le x y⟩

end Parisi.SingleTransfer.Proofs
