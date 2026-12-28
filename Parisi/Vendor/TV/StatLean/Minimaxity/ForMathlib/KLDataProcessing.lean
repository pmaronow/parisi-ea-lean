-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace StatLean.Minimaxity

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

theorem klDiv_map_le {f : α → β} (hf : Measurable f) (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv (μ.map f) (ν.map f) ≤ klDiv μ ν := by
  have hm : MeasurableSpace.comap f mβ ≤ mα := hf.comap_le
  have : IsFiniteMeasure (ν.trim hm) := isFiniteMeasure_trim hm
  by_cases hμν : μ ≪ ν
  · have hmap_ac : μ.map f ≪ ν.map f := hμν.map hf
    by_cases hktop : klDiv μ ν = ⊤
    · rw [hktop]; exact le_top
    ·
      obtain ⟨-, hllr⟩ := klDiv_ne_top_iff.mp hktop
      have hr_int : Integrable (fun x => (μ.rnDeriv ν x).toReal) ν :=
        Measure.integrable_toReal_rnDeriv
      have hh_int : Integrable (fun x => klFun ((μ.rnDeriv ν x).toReal)) ν :=
        (integrable_klFun_rnDeriv_iff hμν).mpr hllr
      have hh_nonneg : (0 : α → ℝ) ≤ᵐ[ν] fun x => klFun ((μ.rnDeriv ν x).toReal) :=
        Filter.Eventually.of_forall fun _ => klFun_nonneg ENNReal.toReal_nonneg

      have hFmeas : Measurable fun y => ENNReal.ofReal
          (klFun (((μ.map f).rnDeriv (ν.map f) y).toReal)) :=
        ENNReal.measurable_ofReal.comp (continuous_klFun.measurable.comp
          (((μ.map f).measurable_rnDeriv (ν.map f)).ennreal_toReal))

      have hbar_eq : (fun x => ((μ.map f).rnDeriv (ν.map f) (f x)).toReal)
          =ᵐ[ν] ν[fun x => (μ.rnDeriv ν x).toReal | MeasurableSpace.comap f mβ] :=
        toReal_rnDeriv_map hμν hf

      have hjensen : (fun x => klFun (ν[fun x => (μ.rnDeriv ν x).toReal |
            MeasurableSpace.comap f mβ] x))
          ≤ᵐ[ν] ν[fun x => klFun ((μ.rnDeriv ν x).toReal) | MeasurableSpace.comap f mβ] :=
        convexOn_klFun.map_condExp_le hm
          (continuous_klFun.lowerSemicontinuous.lowerSemicontinuousOn _)
          (Filter.Eventually.of_forall fun _ => Set.mem_Ici.mpr ENNReal.toReal_nonneg)
          isClosed_Ici hr_int hh_int
      calc klDiv (μ.map f) (ν.map f)
          = ∫⁻ y, ENNReal.ofReal
              (klFun (((μ.map f).rnDeriv (ν.map f) y).toReal)) ∂(ν.map f) :=
            klDiv_eq_lintegral_klFun_of_ac hmap_ac
        _ = ∫⁻ x, ENNReal.ofReal
              (klFun (((μ.map f).rnDeriv (ν.map f) (f x)).toReal)) ∂ν :=
            lintegral_map hFmeas hf
        _ = ∫⁻ x, ENNReal.ofReal
              (klFun (ν[fun x => (μ.rnDeriv ν x).toReal | MeasurableSpace.comap f mβ] x)) ∂ν := by
            refine lintegral_congr_ae ?_
            filter_upwards [hbar_eq] with x hx; rw [hx]
        _ ≤ ∫⁻ x, ENNReal.ofReal
              (ν[fun x => klFun ((μ.rnDeriv ν x).toReal) | MeasurableSpace.comap f mβ] x) ∂ν := by
            refine lintegral_mono_ae ?_
            filter_upwards [hjensen] with x hx
            exact ENNReal.ofReal_le_ofReal hx
        _ = ENNReal.ofReal
              (∫ x, ν[fun x => klFun ((μ.rnDeriv ν x).toReal) | MeasurableSpace.comap f mβ] x ∂ν) :=
            (ofReal_integral_eq_lintegral_ofReal integrable_condExp
              (condExp_nonneg hh_nonneg)).symm
        _ = ENNReal.ofReal (∫ x, klFun ((μ.rnDeriv ν x).toReal) ∂ν) := by
            rw [integral_condExp hm]
        _ = ∫⁻ x, ENNReal.ofReal (klFun ((μ.rnDeriv ν x).toReal)) ∂ν :=
            ofReal_integral_eq_lintegral_ofReal hh_int hh_nonneg
        _ = klDiv μ ν := (klDiv_eq_lintegral_klFun_of_ac hμν).symm
  · rw [klDiv_of_not_ac hμν]; exact le_top

end StatLean.Minimaxity
