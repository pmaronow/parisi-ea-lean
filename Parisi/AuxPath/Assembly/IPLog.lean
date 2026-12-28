module
public import Parisi.AuxPath.Statements.IPLog

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Spatial AuxPath.IP

theorem auxPathIPLog_of_leaves
    (hm : auxPathIPMomentStatement) (hp : auxPathIPImageStatement)
    (hd : auxPathIPDonorLogStatement) (hu : auxPathIPUniformStatement)
    (ha : auxPathIPAddStatement) (he : auxPathIPEnergyStatement)
    (hf : auxPathIPFubiniStatement) (hr : auxPathIPRecursionStatement)
    (hg : Contracts.GaussianStatement)
    (hi : auxPathIPIndexStatement) (hk : auxPathIPAnalyticStatement) :
    auxPathIPLogStatement := by
  intro d L H s
  obtain ⟨hb, hc, _⟩ := hi d L
  obtain ⟨hreg, hiff, hlog, _⟩ := hk d L _ _ _ _ _ hc H s
  obtain ⟨hstep, hnorm⟩ := hm hg d L s
  obtain ⟨hint, heq⟩ := hd d L H s hb hnorm (hp d L s hstep)
  have hsame := hf hu he d L H s hreg
  refine ⟨hiff.mp (hint.congr hsame), ?_⟩
  exact hlog.symm.trans ((integral_congr_ae hsame.symm).trans
    (heq.trans (hr hu ha d L H s hstep (depth d) le_rfl 0)))

end Parisi
