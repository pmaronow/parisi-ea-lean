module
public import Parisi.Gauge.Statements.Action

public section
open MeasureTheory
namespace Parisi

theorem GaugeReference : GaugeReferenceStatement := by
  intro I _
  unfold iid SpinGlass.standardGaussianVector SpinGlass.standardNormal
  rw [Measure.coe_toProbabilityMeasure, Measure.infinitePi_eq_pi]

theorem GaugeEncoding_of_characters (chars : GaugeCharactersStatement)
    (dictionary : GaugeDictionaryStatement) : GaugeEncodingStatement := by
  intro V _ _ a
  exact ⟨(chars V).1, dictionary V (chars V).1 a⟩

theorem GaugeAction_of_encoding (enc : GaugeEncodingStatement)
    (preserve : GaugePreservingStatement) (equiv : GaugeEquivarianceStatement) :
    GaugeActionStatement := by
  intro V _ _ a
  obtain ⟨hc, hd⟩ := enc V a
  refine ⟨fun σ => ?_, equiv V hc a hd⟩
  have hp := preserve V hc (GaugeReference _) σ
  exact ⟨hp.measurable, ProbabilityMeasure.toMeasure_injective hp.map_eq⟩

end Parisi
