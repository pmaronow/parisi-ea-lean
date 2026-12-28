module
public import Parisi.AuxPath.Statements.IPKernel

@[expose] public section
noncomputable section
open MeasureTheory

namespace Parisi
open Spatial AuxPath.IP

theorem auxPathIPAnalytic_of_leaves
    (hb : auxPathIPBaseStatement) (ht : auxPathIPTestStatement)
    (hm : auxPathIPMeasStatement) (hc : auxPathIPCoupleStatement)
    (hr : auxPathIPRegularStatement) (hf : auxPathIPFiberStatement)
    (hl : auxPathIPLipschitzStatement) (ho : auxPathIPOuterStatement)
    (hk : Contracts.AuxKernelStatement) : auxPathIPAnalyticStatement := by
  intro d L Ω A _ _ P k z h H s
  have hu : unitTest (d := d) (L := L) (fun _ _ => 0) :=
    ⟨measurable_const, fun _ _ => (abs_zero : |(0:ℝ)| = 0).le.trans zero_le_one⟩
  have hmeas := (ht d L H s _ hu).1
  have hreg := hr hb hk d L Ω A P k z h H s hmeas
  have comp := hc hm d L Ω A P k z h
  have logComp := comp _ _ (fun a _ => Real.log a) hmeas hmeas measurable_fst.log
  refine ⟨hreg, logComp.1, logComp.2, ?_⟩
  intro F hF
  obtain ⟨_, _, hn, _, _, hd⟩ := ht d L H s F hF
  refine ⟨⟨?_, ?_⟩, ho hm ht hf hl d L Ω A P k z h H s F hF hreg⟩
  · exact fun t => (comp _ _ (fun a _ => Real.log a) (hd t) hmeas measurable_fst.log).2
  · exact (comp _ _ (fun a b => a / b) hn hmeas (measurable_fst.div measurable_snd)).2

end Parisi
