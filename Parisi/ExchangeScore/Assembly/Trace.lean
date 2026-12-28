module
public import Parisi.ExchangeScore.Statements.Trace

public section
namespace Parisi

theorem xsTwice_of_relabel (hcount : XsCountsStatement) (habs : XsFeatureStatement)
    (hnice : XsNiceStatement) (hi : XsInsertSlotsStatement) (hsq : XsSquareStatement)
    (hhalf : XsHalfStatement) (ha : XsAntisymmetricStatement) (hr : XsRelabelStatement)
    (hb : XsBlockSlotsStatement) : XsTwiceStatement := by
  intro d L G n j U hU
  have full := hi d L (n+1) j _ (hi d L n j U hU)
  exact hr d L G n _ _ (hnice d L (n+2) _ full)
    (hnice d L (n+2) _ (hb d L n j U hU))
    (ha d L n (hhalf n (hsq n) (hcount n).2) (habs d L) j U hU)

theorem xsTrace_of_blocks (hnice : XsNiceStatement) (hb : XsBlockSlotsStatement)
    (htwice : XsTwiceStatement) (hsum : XsBlockSumStatement)
    (havg : XsAverageBlocksStatement) : XsTraceStatement := by
  intro d L p x s contract B h n U hU jets y
  calc
    _ = ∑ j, xsSlope p x s j / 2 * xsEval B h (xsDouble n j U) y :=
      Finset.sum_congr rfl fun j _ => congrArg (fun r => xsSlope p x s j / 2 * r) (jets y j).2
    _ = _ := havg d L (xsCond B (xsEnergy h y)) p x s n U
      (fun j => hnice d L (n+2) _ (hb d L n j U hU))
      (fun j => htwice d L _ n j U hU) (hsum d L p x s contract n U)

theorem xsHeatPath_of_regular (hr : XsHeatRegularStatement) : XsHeatPathStatement := by
  intro heat spin rep d L B h n U hU v w hv hw
  have reg := hr spin rep d L B h n U hU
  exact heat (XsJ d L) v w (xsEval B h U) hv hw reg.1 reg.2.2

theorem xsConditional_of_trace (hc : XsCovarianceStatement) (hr : XsHeatRegularStatement)
    (ht : XsTraceStatement) (hp : XsHeatPathStatement) (hv : XsVarianceStatement)
    (hrate : XsRateStatement) : XsConditionalStatement := by
  intro heat spin rep d L hK p x s hs B h n U hU
  have var := hv d L hK p x s
  exact hrate d L p x s B h n U
    (hp heat spin rep d L B h n U hU _ _ var.1 var.2)
    (ht d L p x s (hc d L hK p x s hs) B h n U hU (hr spin rep d L B h n U hU).2.1)

end Parisi
