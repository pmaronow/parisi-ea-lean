module
public import Parisi.AuxKernel.Statements.Adapters

namespace Parisi.AuxKernel.Proofs

open MeasureTheory ProbabilityTheory

private lemma akStepRef_toMeasure_eq {d : Parisi.Dim} {L : Parisi.Side} (a : Parisi.Spatial.Vec d L) :
    (Parisi.akStepRef a).toMeasure
      = (Parisi.iid (Parisi.Torus d L)).toMeasure.map (Parisi.akStep a) := by
  unfold Parisi.akStepRef
  rw [ProbabilityMeasure.toMeasure_map]

public theorem AKEnvelope : Parisi.AKEnvelopeStatement := by
  unfold Parisi.AKEnvelopeStatement
  intro d L a hm hgauss
  unfold Parisi.AKStepCap
  intro c
  have : Nonempty (Parisi.Spin (Parisi.Torus d L)) := ⟨fun _ => true⟩
  have hexp := OAI.IsingPerceptron.finite_gaussian_exponentialNormMoments
    (P := (Parisi.iid (Parisi.Torus d L)).toMeasure) (X := Parisi.akStep a) hm
    (m := fun _ => 0) (v := _) (fun σ => (hgauss σ).map_eq)
  rw [akStepRef_toMeasure_eq a]
  exact hexp c

end Parisi.AuxKernel.Proofs
