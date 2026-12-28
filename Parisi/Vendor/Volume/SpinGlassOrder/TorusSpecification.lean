-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Volume.SpinGlassOrder.FiniteGibbsUpdate
public import Parisi.Vendor.Volume.SpinGlassOrder.MomentTransfer

@[expose] public section

namespace SpinGlass

open MeasureTheory
open scoped Classical ENNReal

noncomputable section

def repeatConfig {d n : ℕ} (σ : Config (Torus d n)) : Config (Lattice d) :=
  fun x => σ (residue n x)

@[fun_prop] theorem repeatConfig_measurable {d n : ℕ} :
    Measurable (repeatConfig (d := d) (n := n)) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

private theorem probabilityMeasure_eq_map_of_integral_eq {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {r : X → Y} (hr : Measurable r)
    (h : ∀ f : Y → ℝ, Measurable f →
      (∫ y, f y ∂(ν : Measure Y)) = ∫ x, f (r x) ∂(μ : Measure X)) :
    (ν : Measure Y) = (μ : Measure X).map r := by
  have : IsProbabilityMeasure ((μ : Measure X).map r) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr inferInstance
  ext1 A hA
  let f := A.indicator (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hA
  have hIndicator (m : Measure Y) : (∫ y, f y ∂m) = (m A).toReal :=
    integral_indicator_one hA
  have hMap := integral_map (μ := (μ : Measure X)) hr.aemeasurable hf.aestronglyMeasurable
  exact (ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top (ν : Measure Y) A) (measure_ne_top ((μ : Measure X).map r) A)).mp
      ((hIndicator ν).symm.trans ((h f hf).trans (hMap.symm.trans (hIndicator _))))

theorem repeatedGibbs_eq_map_finiteGibbsState {d n : ℕ} (ω : Disorder (Torus d n)) :
    (repeatedGibbs ω : Measure (Config (Lattice d))) =
      (finiteGibbsState ω : Measure (Config (Torus d n))).map repeatConfig := by
  apply probabilityMeasure_eq_map_of_integral_eq repeatConfig_measurable
  intro f _
  exact (integral_repeatedGibbs ω f).trans
    (integral_finiteGibbsState ω (fun σ => f (repeatConfig σ))).symm

end

end SpinGlass
