module
public import Parisi.Guerra.Statements.Pressure
public import Parisi.Core.Interface
public import Parisi.Local.Interface

public section
open MeasureTheory
namespace Parisi
open Cascade Contracts

theorem guerraLogControl_of_energy_bound (he : GuerraEnergyBoundStatement)
    (hs : GuerraSpinLogBoundStatement) : GuerraLogControlStatement := by
  intro p V _ _ _ x
  exact hs V (guerraEnergy p x) (guerraBound p x) (he p V x)

theorem guerraSections_of_log_control (hc : GuerraLogControlStatement)
    (hm : GuerraMeasurableLogStatement) (hb : GuerraSectionBoundStatement)
    (hg : GaussianStatement) : GuerraSectionsStatement := by
  intro p V _ _ _ h
  have hbound := hb p V h (hg.2.1 (Edge V) 1)
  apply hbound.mono' ((hm p V).comp (measurable_prodMk_left (x := h))).aestronglyMeasurable
  exact ae_of_all _ fun b => by
    rw [Real.norm_eq_abs]
    exact hc p V (h, b)

theorem guerraLogTransfer_of_joint_energy (hj : GuerraJointLawStatement)
    (he : GuerraEnergyStatement) (hm : GuerraMeasurableLogStatement)
    (hs : SpinKernelStatement) : GuerraLogTransferStatement := by
  intro p V _ _ _
  have hp := hj p V
  have hfun : (fun z => Real.log (partition (profileEnergy p (skK V) z))) =
      guerraLogZ p ∘ guerraDecode p := by
    funext z
    rw [he p V z]
    rfl
  have hint := (hs.2.2.1 V p (skK V)).2.1
  rw [hfun] at hint
  refine ⟨(hp.integrable_comp (hm p V).aestronglyMeasurable).mp hint, ?_⟩
  unfold pressure
  rw [hfun, ← hp.map_eq, integral_map_of_stronglyMeasurable hp.measurable
    (hm p V).stronglyMeasurable]
  rfl

theorem guerraDisintegration_of_sections_transfer (hf : GuerraSectionsStatement)
    (ht : GuerraLogTransferStatement) : GuerraDisintegrationStatement := by
  intro p V _ _ _
  obtain ⟨hint, hpressure⟩ := ht p V
  refine ⟨hf p V, hint.integral_prod_left.div_const (Fintype.card V : ℝ), ?_⟩
  rw [hpressure, integral_prod _ hint, ← integral_div]
  rfl

end Parisi
