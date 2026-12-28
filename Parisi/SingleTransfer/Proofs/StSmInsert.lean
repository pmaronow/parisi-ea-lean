module
public import Parisi.SingleTransfer.Statements.Smoothing

namespace Parisi.SingleTransfer.Proofs

private theorem lin_measurable_aux {I : Type} [Fintype I] (v : I → ℝ) :
    Measurable (fun y : I → ℝ => Parisi.Local.lin v y) := by
  have hc : Continuous (fun y : I → ℝ => Parisi.Local.lin v y) := by
    unfold Parisi.Local.lin
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
  exact hc.measurable

private theorem exp_key_aux (c S : ℝ) (hc : 0 ≤ c) (hS : 0 ≤ S) :
    c * S ≤ Real.exp ((c + 1) * (1 + S)) := by
  have h := Real.add_one_le_exp ((c + 1) * (1 + S))
  nlinarith

private theorem mul_envelope_aux (A c S : ℝ) (hc : 0 ≤ c) (hS : 0 ≤ S) :
    c * S * Real.exp (A * (1 + S)) ≤ Real.exp ((A + c + 1) * (1 + S)) := by
  have h2 : Real.exp ((A + c + 1) * (1 + S))
      = Real.exp ((c + 1) * (1 + S)) * Real.exp (A * (1 + S)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right (exp_key_aux c S hc hS) (Real.exp_pos _).le

public theorem StSmInsert : Parisi.StSmInsertStatement := by
  unfold Parisi.StSmInsertStatement
  intro I _ hD g hg v
  unfold Parisi.ST.Sm.DualFacts at hD
  unfold Parisi.ST.Sm.Growth at hg ⊢
  obtain ⟨hm, A, hA, hb⟩ := hg
  refine ⟨?_, A + ‖v‖ + 1, by linarith [norm_nonneg v], fun y => ?_⟩
  · exact (lin_measurable_aux v).mul hm
  · have hS : 0 ≤ ∑ i, |y i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hlin : |Parisi.Local.lin v y| ≤ ‖v‖ * ∑ i, |y i| := hD.2.2.2 v y
    have hg' : |g y| ≤ Real.exp (A * (1 + ∑ i, |y i|)) := hb y
    show |Parisi.Local.lin v y * g y| ≤ Real.exp ((A + ‖v‖ + 1) * (1 + ∑ i, |y i|))
    rw [abs_mul]
    calc |Parisi.Local.lin v y| * |g y|
        ≤ (‖v‖ * ∑ i, |y i|) * Real.exp (A * (1 + ∑ i, |y i|)) :=
          mul_le_mul hlin hg' (abs_nonneg _) (mul_nonneg (norm_nonneg _) hS)
      _ ≤ Real.exp ((A + ‖v‖ + 1) * (1 + ∑ i, |y i|)) :=
          mul_envelope_aux A ‖v‖ _ (norm_nonneg _) hS

end Parisi.SingleTransfer.Proofs
