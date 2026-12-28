module
public import Parisi.LocalChain.Statements.Norm

namespace Parisi.LocalChain.Proofs

private theorem act_mul_apply {d : Dim} {L : Side} (A B : Parisi.Spatial.Mat d L)
    (v : Parisi.Spatial.Vec d L) (x : Parisi.Torus d L) :
    Parisi.Spatial.act (Parisi.Spatial.mul A B) v x
      = Parisi.Spatial.act A (Parisi.Spatial.act B v) x := by
  simp only [Parisi.Spatial.act, Parisi.Spatial.mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

public theorem LCNormActMul : Parisi.LCNormActMulStatement := by
  unfold Parisi.LCNormActMulStatement
  intro d L A B v
  funext x
  exact act_mul_apply A B v x

end Parisi.LocalChain.Proofs

namespace Parisi

public theorem LCNormActMul : Parisi.LCNormActMulStatement :=
  Parisi.LocalChain.Proofs.LCNormActMul

end Parisi
