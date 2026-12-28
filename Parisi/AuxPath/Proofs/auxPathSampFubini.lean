module
public import Parisi.AuxPath.Statements.Sampling

namespace Parisi.AuxPath.Proofs

open MeasureTheory

private theorem treeLaw_isFiniteMeasure (d : Parisi.Dim) (L : Parisi.Side) :
    IsFiniteMeasure (Parisi.Spatial.treeLaw d L) := by
  unfold Parisi.Spatial.treeLaw Parisi.Cascade.markedLaw
  infer_instance

private theorem ambient_isFiniteMeasure (d : Parisi.Dim) (L : Parisi.Side) :
    IsFiniteMeasure (Parisi.Spatial.ambient d L) := by
  have := treeLaw_isFiniteMeasure d L
  unfold Parisi.Spatial.ambient
  infer_instance

public theorem auxPathSampFubini : Parisi.auxPathSampFubiniStatement := by
  unfold Parisi.auxPathSampFubiniStatement
  intro p d L s F hmeas hae
  have := treeLaw_isFiniteMeasure d L
  have := ambient_isFiniteMeasure d L

  have hbound : ∀ᵐ w ∂(Parisi.Spatial.ambient d L),
      |Parisi.AuxPath.sampObservable p s F w| ≤ 1 := by
    unfold Parisi.Spatial.ambient
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr (ae_of_all _ fun z => hae z)
    exact measurableSet_le (continuous_abs.measurable.comp hmeas) measurable_const
  have hbound' : ∀ᵐ w ∂(Parisi.Spatial.ambient d L),
      ‖Parisi.AuxPath.sampObservable p s F w‖ ≤ 1 :=
    hbound.mono fun w hw => by rw [Real.norm_eq_abs]; exact hw
  have hint : Integrable (Parisi.AuxPath.sampObservable p s F) (Parisi.Spatial.ambient d L) :=
    (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable hbound'
  refine ⟨hint, ?_⟩

  have hlm : Parisi.Spatial.leafMean p s F =
      ∫ w, Parisi.AuxPath.sampObservable p s F w ∂(Parisi.Spatial.ambient d L) := rfl
  rw [hlm]
  unfold Parisi.Spatial.ambient at hint ⊢
  exact integral_prod _ hint

end Parisi.AuxPath.Proofs
