module
public import Parisi.AuxPath.Statements.IPMark

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Spatial AuxPath.IP

theorem auxPathIPMark_of_leaves
    (hm : auxPathIPMultStatement) (he : auxPathIPTerminalStatement)
    (hf : auxPathIPFactorStatement) (hp : auxPathIPProjectStatement)
    (hd : auxPathIPDonorMarkStatement) (hq : auxPathIPQuotientStatement)
    (hr : auxPathIPRetainedStatement) (ht : auxPathIPTestStatement)
    (hs : smoothInput) (hi : auxPathIPIndexStatement) (hk : auxPathIPAnalyticStatement)
    (hl : auxPathIPLogStatement) : auxPathIPDerivativeStatement := by
  intro d L H s F hF hB
  have hu : unitTest F := ⟨hF, hB⟩
  obtain ⟨hb, hc, hn⟩ := hi d L
  obtain ⟨hcReg, _, _, hcObs⟩ := hk d L _ _ _ _ _ hc H s
  obtain ⟨hnReg, hnInt, _, hnObs⟩ := hk d L _ _ _ _ _ hn H s
  have hcEq := (hcObs F hu).1.2
  obtain ⟨hnEq, hnDer⟩ := hnObs F hu
  have hdif := (hnDer (hnInt.mpr (hl d L H s).1)).2
  obtain ⟨hcW, hnW⟩ := hf he d L H s
  have hcR := hr hq ht d L _ _ _ _ _ _ H s F hc hu hcReg hcW
  have hnR := hr hq ht d L _ _ _ _ _ _ H s F hn hu hnReg hnW
  have hmark := hd hp ht d L H s F hu hb (hm hs d L H s hb)
  have hmean := hcEq.symm.trans (hcR.symm.trans (hmark.trans hnR))
  have hpath := congrArg (fun g : ℝ → ℝ => deriv g 0) (funext hnEq.1)
  exact hmean.trans (hdif.deriv.symm.trans hpath)

end Parisi
