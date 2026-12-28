module
public import Parisi.Profile.Statements.Blocks

namespace Parisi.Profile.Proofs

open MeasureTheory

private theorem coshTest_continuous (h : ℝ) :
    Continuous fun y : ℝ => 2 * Real.cosh (h + y) :=
  continuous_const.mul (Real.continuous_cosh.comp (continuous_const.add continuous_id))

private theorem integral_cosh_map {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (φ : Ω → ℝ) (hφ : Measurable φ) (h : ℝ) :
    ∫ y, 2 * Real.cosh (h + y) ∂(μ.map φ) = ∫ x, 2 * Real.cosh (h + φ x) ∂μ :=
  integral_map hφ.aemeasurable (coshTest_continuous h).aestronglyMeasurable

private theorem coshTest_integrable_map {Ω : Type} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (μ0 : Measure Ω) [IsFiniteMeasure μ0]
    (φ : Ω → ℝ) (hφ : Measurable φ) (h : ℝ) :
    Integrable (fun y : ℝ => 2 * Real.cosh (h + y)) (μ0.map φ) := by
  rw [integrable_map_measure (coshTest_continuous h).aestronglyMeasurable hφ.aemeasurable]
  exact Integrable.of_finite

public theorem profileCoshImage : Parisi.profileCoshImageStatement := by
  intro p V _ _ K i h e
  have hm : Measurable (Parisi.Local.incident p K i e.2) := measurable_of_finite _
  have hμ : ((Parisi.profileNu p K i e).toMeasure) =
      (((Parisi.deleteSite p K i).realized e.1).toMeasure.map (Parisi.Local.incident p K i e.2)) :=
    rfl
  constructor
  · rw [hμ]
    exact coshTest_integrable_map _ _ hm h
  · show ∫ y, 2 * Real.cosh (h + y) ∂((Parisi.profileNu p K i e).toMeasure) =
        ∫ τ, 2 * Real.cosh (h + Parisi.Local.incident p K i e.2 τ)
          ∂(((Parisi.deleteSite p K i).realized e.1).toMeasure)
    rw [hμ]
    exact integral_cosh_map _ _ hm h

end Parisi.Profile.Proofs
