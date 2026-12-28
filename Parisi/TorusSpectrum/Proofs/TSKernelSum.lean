module
public import Parisi.TorusSpectrum.Statements.Fourier

namespace Parisi.TorusSpectrum.Proofs

private theorem filter_dist_one_eq_neighbors (d : Dim) (L : Side) (x : Torus d L)
    (hx : ∀ y, y ∈ (Parisi.neighbors x).val ↔ Parisi.torusDist x y = 1) :
    Finset.univ.filter (fun y : Torus d L => Parisi.torusDist x y = 1) =
      (Parisi.neighbors x).val := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (hx y).symm

public theorem TSKernelSum : Parisi.TSKernelSumStatement := by
  unfold Parisi.TSKernelSumStatement
  intro d L x hx v
  unfold Parisi.Spatial.act Parisi.torusK
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter, filter_dist_one_eq_neighbors d L x hx, Finset.mul_sum]

end Parisi.TorusSpectrum.Proofs
