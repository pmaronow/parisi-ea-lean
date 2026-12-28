module
public import Parisi.FiniteRecursion.Statements.Scalar

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory Set

private lemma cumulative_monotone (ν : OrderLaw) : Monotone (cumulative ν) := by
  intro s t hst
  unfold cumulative
  exact measureReal_mono (fun x (hx : x.val ≤ s) => le_trans hx hst)

private lemma cumulative_mul_intervalIntegrable (ν : OrderLaw) :
    IntervalIntegrable (fun s => s * cumulative ν s) volume 0 1 := by
  have hf : IntervalIntegrable (cumulative ν) volume 0 1 :=
    (cumulative_monotone ν).intervalIntegrable
  exact hf.continuousOn_mul continuousOn_id

private lemma penalty_eq_half_complement (ν : OrderLaw) :
    penalty ν = (1 - moment ν 2) / 2 :=
  SpinGlass.integral_mul_cumulative ν

private lemma penalty_eq_fun : penalty = fun ν : OrderLaw => (1 - moment ν 2) / 2 :=
  funext penalty_eq_half_complement

public theorem Penalty : Parisi.FiniteRecursion.PenaltyStatement := by
  refine ⟨?_, fun ν => ⟨cumulative_mul_intervalIntegrable ν, penalty_eq_half_complement ν⟩⟩
  rw [penalty_eq_fun]
  exact (continuous_const.sub (SpinGlass.continuous_overlapMoment 2)).div_const 2

end Parisi.FiniteRecursion.Proofs
