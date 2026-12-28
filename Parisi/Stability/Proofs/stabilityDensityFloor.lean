module
public import Parisi.Stability.Statements.Segment

namespace Parisi.Stability.Proofs

open ProbabilityTheory Set
open scoped NNReal

private lemma gaussianPDFReal_zero_continuous (v : ℝ≥0) :
    Continuous (gaussianPDFReal 0 v) := by
  unfold gaussianPDFReal
  fun_prop

public theorem stabilityDensityFloor : Parisi.stabilityDensityFloorStatement := by
  intro v hv a b hab
  obtain ⟨x0, hx0, hmin⟩ :=
    (isCompact_Icc (a := a) (b := b)).exists_isMinOn
      (Set.nonempty_Icc.mpr hab) (gaussianPDFReal_zero_continuous v).continuousOn
  refine ⟨gaussianPDFReal 0 v x0, gaussianPDFReal_pos 0 v x0 hv, fun x hx => ?_⟩
  exact (isMinOn_iff.mp hmin) x hx

end Parisi.Stability.Proofs
