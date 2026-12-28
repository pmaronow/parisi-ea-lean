module
public import Parisi.Gaussian.Statements.Joint
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

namespace Parisi.Gaussian.Proofs

public theorem GaussianDualRows : Parisi.GaussianDualRowsStatement := by
  intro K _ L
  classical
  refine ⟨fun k => (L.comp (ContinuousLinearMap.single ℝ (fun _ : K => ℝ) k)) 1, ?_⟩
  funext z
  refine Eq.trans (ContinuousLinearMap.sum_comp_single ℝ (fun _ : K => ℝ) L z).symm ?_
  unfold Parisi.Local.lin
  refine Finset.sum_congr rfl ?_
  intro k _
  have h := map_smul (L.comp (ContinuousLinearMap.single ℝ (fun _ : K => ℝ) k)) (z k) (1 : ℝ)
  simp only [smul_eq_mul, mul_one] at h
  dsimp only
  rw [h]
  ring

end Parisi.Gaussian.Proofs
