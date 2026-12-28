module
public import Parisi.Typical.Statements.Geometry

namespace Parisi.Typical.Proofs

open MeasureTheory

private lemma reindex_continuous (c : ℝ) (e : Equiv.Perm ℕ) :
    Continuous (fun R : Overlaps c => fun i j => R (e i) (e j)) :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (e j)).comp (continuous_apply (e i))

private lemma reindex_map_continuous (c : ℝ) (e : Equiv.Perm ℕ) :
    Continuous (fun P : Law (Overlaps c) => P.map (fun R i j => R (e i) (e j))) :=
  ProbabilityMeasure.continuous_map (reindex_continuous c e)

public theorem TypicalPermutation : Parisi.TypicalPermutationStatement := by
  unfold Parisi.TypicalPermutationStatement
  intro c
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun e =>
    isClosed_eq (reindex_map_continuous c e) continuous_id

end Parisi.Typical.Proofs
