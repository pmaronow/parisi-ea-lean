module
public import Parisi.AuxKernel.Statements.Kernel

namespace Parisi.AuxKernel.Proofs

open MeasureTheory

theorem akSingletonMass_measurable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] {w : Y → Parisi.Law X} (hw : Measurable w) (x : X) :
    Measurable fun y => (w y).toMeasure {x} :=
  (Measure.measurable_coe (measurableSet_singleton x)).comp (measurable_subtype_coe.comp hw)

theorem akLowerIntegral_measurable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [Countable X] [MeasurableSingletonClass X] {w : Y → Parisi.Law X} (hw : Measurable w)
    {g : Y → X → ENNReal} (hg : ∀ x, Measurable fun y => g y x) :
    Measurable fun y => ∫⁻ x, g y x ∂(w y).toMeasure := by
  have hsum : (fun y => ∫⁻ x, g y x ∂(w y).toMeasure) =
      fun y => ∑' x, g y x * (w y).toMeasure {x} := by
    funext y
    exact lintegral_countable' _
  rw [hsum]
  refine Measurable.tsum fun x => ?_
  exact (hg x).mul (akSingletonMass_measurable hw x)

public theorem AKCountableIntegral : Parisi.AKCountableIntegralStatement := by
  intro X Y _ _ _ _ w hw f hf
  have hpos : ∀ y, ∫ x, Real.exp (f y x) ∂(w y).toMeasure =
      ENNReal.toReal (∫⁻ x, ENNReal.ofReal (Real.exp (f y x)) ∂(w y).toMeasure) := by
    intro y
    refine integral_eq_lintegral_of_nonneg_ae ?_ ?_
    · exact ae_of_all _ fun x => (Real.exp_pos (f y x)).le
    · exact (measurable_of_countable _).aestronglyMeasurable
  have hfun : (fun y => ∫ x, Real.exp (f y x) ∂(w y).toMeasure) =
      fun y => ENNReal.toReal (∫⁻ x, ENNReal.ofReal (Real.exp (f y x)) ∂(w y).toMeasure) :=
    funext hpos
  rw [hfun]
  exact (akLowerIntegral_measurable hw (fun x => (hf x).exp.ennreal_ofReal)).ennreal_toReal

end Parisi.AuxKernel.Proofs
