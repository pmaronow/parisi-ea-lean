module
public import Parisi.PoissonArrival.Statements.Cloud

namespace Parisi.PoissonArrival.Proofs

open MeasureTheory
open scoped ENNReal

private lemma cloudSum_eq_tsum_fin (f : ℝ → ℝ) (e : ℕ → ℕ × (ℕ → ℝ)) :
    Parisi.Cascade.cloudSum f e =
      ∑' n, ∑ j : Fin (e n).1, ENNReal.ofReal (f ((e n).2 j)) := by
  unfold Parisi.Cascade.cloudSum
  refine tsum_congr fun n => ?_
  exact (Fin.sum_univ_eq_sum_range (fun j => ENNReal.ofReal (f ((e n).2 j))) (e n).1).symm

public theorem OccupiedIntegral : Parisi.PoissonArrival.OccupiedIntegralStatement := by
  unfold Parisi.PoissonArrival.OccupiedIntegralStatement
  intro f hf e
  rw [cloudSum_eq_tsum_fin]
  exact OAI.IsingPerceptron.labeledPoissonMeasure_lintegral e hf.ennreal_ofReal

end Parisi.PoissonArrival.Proofs
