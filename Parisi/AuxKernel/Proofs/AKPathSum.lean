module
public import Parisi.AuxKernel.Statements.Fields

namespace Parisi.AuxKernel.Proofs

public theorem AKPathSum : Parisi.AKPathSumStatement := by
  intro d L a τ σ α
  simp only [Parisi.akStep,
    Parisi.Spatial.twist, Parisi.Spatial.leafField, Parisi.Spatial.pathAt,
    Parisi.Cascade.pathMarks]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  ext i
  simp [Fin.is_lt]

end Parisi.AuxKernel.Proofs
