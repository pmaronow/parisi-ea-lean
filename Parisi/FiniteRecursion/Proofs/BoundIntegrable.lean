module
public import Parisi.FiniteRecursion.Statements.Closure

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace Parisi.FiniteRecursion.Proofs

private lemma abs_id_integrable_gaussian (v : NNReal) :
    Integrable (fun h : ℝ => |h|) (gaussianReal 0 v) :=
  (memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ := 0) (v := v) 1)).abs

public theorem BoundIntegrable : Parisi.FiniteRecursion.BoundIntegrableStatement := by
  unfold Parisi.FiniteRecursion.BoundIntegrableStatement
  intro p
  unfold Parisi.FiniteRecursion.fieldBound Parisi.FiniteRecursion.field
  exact (((integrable_const (Real.log 2)).add (abs_id_integrable_gaussian p.γ.toNNReal)).add
    (integrable_const (p.t / 2)))

end Parisi.FiniteRecursion.Proofs
