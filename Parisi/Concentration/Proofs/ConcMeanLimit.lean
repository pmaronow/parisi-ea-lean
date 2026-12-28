module
public import Parisi.Concentration.Statements.Tails

namespace Parisi.Concentration.Proofs

open MeasureTheory Filter Topology

public theorem ConcMeanLimit : Parisi.ConcMeanLimitStatement := by
  unfold Parisi.ConcMeanLimitStatement
  intro n Q f Z hf hZc hZb hlim
  have hbound_int : Integrable (fun x => |f x| + 1) Q.toMeasure :=
    hf.abs.add (integrable_const 1)
  refine tendsto_integral_of_dominated_convergence (fun x => |f x| + 1)
    (fun k => (hZc k).aestronglyMeasurable) hbound_int
    (fun k => Filter.Eventually.of_forall fun x => ?_)
    (Filter.Eventually.of_forall hlim)
  rw [Real.norm_eq_abs]
  exact hZb k x

end Parisi.Concentration.Proofs
