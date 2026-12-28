module
public import Parisi.PeriodicCompactness.Statements.Lift

public section
open MeasureTheory
namespace Parisi
open Contracts

theorem pcEnergy_of_reindex (hg : GeometryStatement) (hs : pcSideKernelStatement)
    (hd : pcTorusDirectionsStatement) (ho : pcOutsideStatement) (hz : pcZeroBondsStatement)
    (hr : pcReindexStatement) (hc : pcCancelStatement) : pcEnergyStatement := by
  intro p d n
  rw [hs d n]
  filter_upwards [hz p _ (torusK d (pcSide n) 0)] with ω hω
  exact (hr d _ (hd hg d (pcSide n)) ω (fun e he => hω e (ho hg d _ e he))).trans
    (hc p d (pcSide n) ω)

theorem pcSpinRepeat_of_energy (hk : SpinKernelStatement)
    (hstate : pcFiniteStateStatement) (he : pcEnergyStatement) : pcSpinRepeatStatement := by
  intro p d n
  filter_upwards [he p d n] with ω hω
  apply ProbabilityMeasure.toMeasure_injective
  refine (SpinGlass.repeatedGibbs_eq_map_finiteGibbsState ω).trans ?_
  have eq := (hstate hk (Torus d (pcSide n)) ω).trans (congrArg boltzmann hω)
  exact congrArg (fun G : Law (Spin (Torus d (pcSide n))) =>
    G.toMeasure.map (fun σ => σ ∘ reduceSide (pcSide n))) eq

theorem pcProjectRegular_of_read (h : pcReadContinuousStatement) :
    pcProjectRegularStatement := by
  intro p d
  have hr := h p d _ (pcLatticeSteps d)
  exact ⟨(hr.comp continuous_fst).prodMk continuous_snd,
    (hr.measurable.comp measurable_fst).prodMk measurable_snd⟩

theorem pcJointLaw_of_repeat (hk : SpinKernelStatement) (hr : pcReadContinuousStatement)
    (hp : pcProjectRegularStatement) (ht : pcTorusLawStatement)
    (hs : pcSpinRepeatStatement) (hd : pcReadRepeatStatement) : pcJointLawStatement := by
  intro p d n
  apply ProbabilityMeasure.toMeasure_injective
  change (SpinGlass.torusJointLaw (pcB d (n+1)) p.t p.γ).map (pcProject p d) =
    (periodicLaw p d (pcSide n)).toMeasure
  have hm := (hk.2.2.2 p d (pcSide n)).2
  have hm' := (hr p d _ (pcTorusSteps d (pcSide n))).measurable
  rw [SpinGlass.torusJointLaw, Measure.map_map (hp p d).2 SpinGlass.torusJointLaw_map_measurable,
    periodicLaw, ProbabilityMeasure.toMeasure_map, ← ht p d n]
  refine Eq.trans ?_ (Measure.map_map hm hm').symm
  apply Measure.map_congr
  filter_upwards [hs p d n] with ω hω
  exact Prod.ext (hd p d n ω) hω

end Parisi
