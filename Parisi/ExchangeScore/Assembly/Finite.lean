module
public import Parisi.ExchangeScore.Statements.Finite

public section
namespace Parisi

theorem xsFirst_of_centered (hnice : XsNiceStatement) (hw : XsWeightsStatement)
    (ht : XsTuplesStatement) (hline : XsWeightLineStatement) (hq : XsQuotientStatement)
    (hprod : XsProductStatement) (hc : XsCenteredStatement) (hf : XsFreshStatement)
    (hr : XsRecenterStatement) (hslot : XsInsertSlotsStatement) : XsFirstStatement := by
  intro spin rep d L B h y j n U hU
  have mass := hw spin d L B
  have dq := hq d L B mass h y j (hline d L B h y j)
  have D := hc hprod d L B (ht rep d L B mass) h y j dq n U hU
  have good := hnice d L n U hU
  have good' := hnice d L (n+1) _ (hslot d L n j U hU)
  have eq := hr d L (xsCond B (xsEnergy h y)) j n U good good'
    (hf rep d L _ j n U hU good)
  exact (congrArg (fun r => HasDerivAt (fun a => xsEval B h U (xsLine y j a)) r 0) eq).mp D

theorem xsRegular_of_first (hnice : XsNiceStatement) (hw : XsWeightsStatement)
    (ht : XsTuplesStatement) (hsmooth : XsSmoothStatement) (hslot : XsInsertSlotsStatement)
    (hfirst : XsFirstStatement) (hdir : XsDirectionStatement) (habs : XsFeatureStatement)
    (hsize : XsInsertSizeStatement) (henv : XsEnvelopeStatement) : XsHeatRegularStatement := by
  intro spin rep d L B h n U hU
  have mass := hw spin d L B
  have smooth := hsmooth d L B mass (ht rep d L B mass) h n U hU
  have step := hfirst spin rep d L B h
  have jets : xsJets B h n U := by
    intro y j
    exact hdir d L _ (xsEval B h (xsInsert n j U)) j smooth
      (fun z => step z j n U hU) y _ (step y j (n+1) _ (hslot d L n j U hU))
  exact ⟨smooth, jets, henv d L B h n U (hnice d L n U hU) jets (hsize d L (habs d L))⟩

end Parisi
