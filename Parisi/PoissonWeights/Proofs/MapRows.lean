module
public import Parisi.PoissonWeights.Statements.Forest

namespace Parisi.PoissonWeights.Proofs

open MeasureTheory

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

private lemma row_map_measurable (f : X → Y) (hf : Measurable f) :
    Measurable (fun g : ℕ → X => fun k => f (g k)) :=
  Measurable.of_eval (fun k => hf.comp (measurable_pi_apply k))

private lemma row_map_preserving (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : X → Y)
    (hf : MeasurePreserving f μ ν) :
    MeasurePreserving (fun g : ℕ → X => fun k => f (g k))
      (Measure.infinitePi fun _ : ℕ => μ) (Measure.infinitePi fun _ : ℕ => ν) := by
  refine ⟨row_map_measurable f hf.measurable, ?_⟩
  have h := Measure.infinitePi_map_pi (fun _ : ℕ => μ) (f := fun _ : ℕ => f)
    (fun _ => hf.measurable)
  simpa [hf.map_eq] using h

private lemma rows_map_preserving (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : X → Y)
    (hf : MeasurePreserving f μ ν) :
    MeasurePreserving (fun g : ℕ → ℕ → X => fun n k => f (g n k))
      (Parisi.PoissonWeights.rows μ) (Parisi.PoissonWeights.rows ν) := by
  unfold Parisi.PoissonWeights.rows
  have hrow := row_map_preserving μ ν f hf
  refine ⟨Measurable.of_eval (fun n =>
    (row_map_measurable f hf.measurable).comp (measurable_pi_apply n)), ?_⟩
  have h := Measure.infinitePi_map_pi
    (fun _ : ℕ => Measure.infinitePi fun _ : ℕ => μ)
    (f := fun _ : ℕ => fun g : ℕ → X => fun k => f (g k))
    (fun _ => hrow.measurable)
  simpa [hrow.map_eq] using h

public theorem MapRows : Parisi.PoissonWeights.MapRowsStatement := by
  intro X Y _ _ μ ν _ _ f hf
  exact rows_map_preserving μ ν f hf

end Parisi.PoissonWeights.Proofs
