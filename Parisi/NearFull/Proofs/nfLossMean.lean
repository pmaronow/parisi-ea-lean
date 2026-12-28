module
public import Parisi.NearFull.Statements.Selection

namespace Parisi.NearFull.Proofs

private theorem distinguished_add_aux {V : Type} [Fintype V] [DecidableEq V] (α : ℝ)
    (f g : Finset V → ℝ) :
    Parisi.Local.distinguished α (fun s => f s + g s) =
      Parisi.Local.distinguished α f + Parisi.Local.distinguished α g := by
  unfold Parisi.Local.distinguished
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · ring
  · ring

public theorem nfLossMean : Parisi.nfLossMeanStatement := by
  intro p V _ _ K α
  unfold Parisi.nfLoss Parisi.Local.meanGap
  rw [distinguished_add_aux, distinguished_add_aux, distinguished_add_aux]

end Parisi.NearFull.Proofs
