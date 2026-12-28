module
public import Parisi.CascadeSamples.Statements.Forest
public import Mathlib.Probability.ProductMeasure

namespace Parisi.CascadeSamples.Proofs

open MeasureTheory Parisi.Cascade

public theorem Flatten : Parisi.CascadeSamples.FlattenStatement := by
  intro r b
  refine ⟨?_, ?_⟩
  ·
    exact (MeasurableEquiv.piCurry (fun (_ : Fin r) (_ : Branches _) => Cloud)).symm.measurable
  ·
    have key := MeasureTheory.Measure.infinitePi_map_piCurry_symm
      (X := fun (_ : Fin r) (_ : Branches _) => Cloud)
      (μ := fun (i : Fin r) (_ : Branches i.val) => (arrivals (b i.val)).toMeasure)
    exact key

end Parisi.CascadeSamples.Proofs
