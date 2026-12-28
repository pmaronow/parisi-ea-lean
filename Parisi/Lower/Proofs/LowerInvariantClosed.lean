module
public import Parisi.Lower.Statements.Topology

namespace Parisi.Lower.Proofs

open MeasureTheory Set Topology

private lemma relabel_continuous {C : ℝ} (e : Equiv.Perm ℕ) :
    Continuous (fun (R : ℕ → ℕ → Box C) (i j : ℕ) => R (e i) (e j)) :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (e j)).comp (continuous_apply (e i))

private lemma fixed_closed {C : ℝ} (e : Equiv.Perm ℕ) :
    IsClosed {P : Law (ℕ → ℕ → Box C) | P.map (fun R i j => R (e i) (e j)) = P} :=
  isClosed_eq (ProbabilityMeasure.continuous_map (relabel_continuous e)) continuous_id

public theorem LowerInvariantClosed : Parisi.LowerInvariantClosedStatement := by
  unfold Parisi.LowerInvariantClosedStatement
  intro C
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun e => fixed_closed e

end Parisi.Lower.Proofs
