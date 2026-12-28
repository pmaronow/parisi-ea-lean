module
public import Parisi.GrowingComparison.Statements.Root

namespace Parisi.GrowingComparison.Proofs

open Parisi

private theorem act_low_apply (d : Dim) (L : Side) (v : Spatial.Vec d L) (x : Torus d L) :
    Spatial.act (Spatial.low d L) v x = v x - Spatial.act (Spatial.high d L) v x := by
  simp only [Spatial.act, Spatial.low, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
    Spatial.identity, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

public theorem gcSplit : Parisi.gcSplitStatement := by
  unfold Parisi.gcSplitStatement
  intro d L σ x
  have hLo : Spatial.gradLo d L σ x =
      Spatial.grad d L σ x - Spatial.act (Spatial.high d L) (Spatial.grad d L σ) x :=
    act_low_apply d L (Spatial.grad d L σ) x
  have hHi : Spatial.gradHi d L σ x = Spatial.act (Spatial.high d L) (Spatial.grad d L σ) x :=
    rfl
  rw [hLo, hHi]
  ring

end Parisi.GrowingComparison.Proofs
