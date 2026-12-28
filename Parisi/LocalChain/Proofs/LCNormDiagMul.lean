module
public import Parisi.LocalChain.Statements.Norm

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial

private theorem diagMul_apply {d : Dim} {L : Side} (v : Vec d L) (A : Mat d L)
    (x y : Torus d L) :
    mul (diag v) A x y = v x * A x y := by
  unfold mul diag
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

public theorem LCNormDiagMul : Parisi.LCNormDiagMulStatement := by
  unfold Parisi.LCNormDiagMulStatement
  intro d L v A x y
  exact diagMul_apply v A x y

end Parisi.LocalChain.Proofs

namespace Parisi

public theorem LCNormDiagMul : Parisi.LCNormDiagMulStatement :=
  Parisi.LocalChain.Proofs.LCNormDiagMul

end Parisi
