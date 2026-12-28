module
public import Parisi.PinSeries.Statements.Limit

namespace Parisi.PinSeries.Proofs

open Filter Topology

private theorem psEval_limit_of_tuple {d : Parisi.Dim} {L : Parisi.Side}
    (hT : Parisi.PsTupleStatement) (G : ℕ → Parisi.PsLaw d L) (H : Parisi.PsLaw d L)
    (hG : Parisi.psAtomLimit G H) (n : ℕ) (U : Parisi.Spatial.Test d L)
    (hU : Parisi.Spatial.First n U) :
    Tendsto (fun r => Parisi.psEval (G r) U) atTop (𝓝 (Parisi.psEval H U)) := by
  refine Tendsto.congr (fun r => (hT d L n U hU (G r)).symm) ?_
  rw [hT d L n U hU H]
  apply tendsto_finsetSum
  intro v _
  apply Tendsto.const_mul
  apply tendsto_finsetProd
  intro j _
  exact hG (v j)

public theorem PsEvalLimit : Parisi.PsEvalLimitStatement := by
  unfold Parisi.PsEvalLimitStatement
  intro hT d L G H hG n U hU
  exact psEval_limit_of_tuple hT G H hG n U hU

end Parisi.PinSeries.Proofs
