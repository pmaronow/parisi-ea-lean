module
public import Parisi.Typical.Statements.Regression

namespace Parisi.Typical.Proofs

open MeasureTheory

private lemma integrable_real_of_continuous {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ] {G : X → ℝ}
    (hG : Continuous G) : Integrable G μ :=
  hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_complex_of_continuous {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ] {H : X → ℂ}
    (hH : Continuous H) : Integrable H μ :=
  hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

public theorem TypicalCovExpand : Parisi.TypicalCovExpandStatement := by
  intro X _ _ _ _ P G H hG hH
  unfold Parisi.Typical.cov
  have hGi : Integrable G P.toMeasure := integrable_real_of_continuous P.toMeasure hG
  have hHi : Integrable H P.toMeasure := integrable_complex_of_continuous P.toMeasure hH
  have hGHc : Continuous (fun x => (G x : ℂ) * H x) :=
    (Complex.continuous_ofReal.comp hG).mul hH
  have hGH : Integrable (fun x => (G x : ℂ) * H x) P.toMeasure :=
    integrable_complex_of_continuous P.toMeasure hGHc
  have hcongr : (fun x => (↑(G x - ∫ y, G y ∂P.toMeasure) : ℂ) * H x)
      = fun x => (G x : ℂ) * H x - (↑(∫ y, G y ∂P.toMeasure) : ℂ) * H x := by
    funext x
    rw [Complex.ofReal_sub, sub_mul]
  rw [hcongr, integral_sub hGH (hHi.const_mul _), integral_const_mul]

end Parisi.Typical.Proofs
