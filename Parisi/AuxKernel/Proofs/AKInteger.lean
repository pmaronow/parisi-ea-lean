module
public import Parisi.AuxKernel.Statements.Adapters

namespace Parisi.AuxKernel.Proofs

public theorem AKInteger : Parisi.AKIntegerStatement := by
  intro X Y _ _ μ _ ν H v V hH hpres hv n
  exact OAI.IsingPerceptron.gaussian_partition_moments (μ := μ) (ν := ν.toMeasure) hH
    (fun s => (hpres s).map_eq) (fun _ => hv) n

end Parisi.AuxKernel.Proofs
