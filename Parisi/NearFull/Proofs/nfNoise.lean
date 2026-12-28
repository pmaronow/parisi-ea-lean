module
public import Parisi.NearFull.Statements.Factor
public import Mathlib.Probability.Independence.InfinitePi

namespace Parisi.NearFull.Proofs

open MeasureTheory ProbabilityTheory

variable {U V : Type}

private theorem iid_toMeasure_eq_infinitePi (I : Type) :
    (Parisi.iid I).toMeasure =
      Measure.infinitePi (fun _ : I => gaussianReal 0 1) :=
  rfl

private theorem nfNoise_measurable (f : U ↪ V) :
    Measurable (Parisi.nfNoise f) :=
  Measurable.of_eval fun i => measurable_pi_apply (Parisi.nfCols f i)

private theorem nfNoise_map_eq (f : U ↪ V) :
    (Measure.infinitePi (fun _ : Parisi.Features V => gaussianReal 0 1)).map
        (Parisi.nfNoise f) =
      Measure.infinitePi (fun _ : Parisi.Features U => gaussianReal 0 1) :=
  Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Parisi.Features V => gaussianReal 0 1) (Parisi.nfCols f).injective

public theorem nfNoise : Parisi.nfNoiseStatement := by
  intro U V f
  refine ⟨nfNoise_measurable f, ?_⟩
  rw [iid_toMeasure_eq_infinitePi, iid_toMeasure_eq_infinitePi]
  exact nfNoise_map_eq f

end Parisi.NearFull.Proofs
