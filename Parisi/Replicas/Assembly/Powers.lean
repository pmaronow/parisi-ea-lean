module
public import Parisi.Replicas.Statements.Powers
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Function.LocallyIntegrable

public section
open MeasureTheory
namespace Parisi

theorem repPrefixIntegral_of_sample (sample : RepSampleLawStatement) :
    RepPrefixIntegralStatement := by
  intro V _ n h hc G
  have hp := sample _ G n Fin.val Fin.val_injective
  have hi : Integrable h (Measure.pi (fun _ : Fin n => G.toMeasure)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact ⟨hi, hp.integrable_comp_of_integrable hi, hp.hasLaw.integral_comp hi.aestronglyMeasurable⟩

theorem repPrefix_of_power (power : RepPowerStatement) (ev : RepPrefixIntegralStatement) :
    RepPrefixStatement := by
  intro V _ n h hc
  rw [funext (fun G => (ev V n h hc G).2.2)]
  exact (ProbabilityMeasure.continuous_integral_continuousMap
    (⟨h, hc⟩ : C(Fin n → Spin V, ℝ))).comp (power V n)

end Parisi
