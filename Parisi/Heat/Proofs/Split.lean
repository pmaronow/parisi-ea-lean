module
public import Parisi.Heat.Statements.Product
import all Parisi.Vendor.Spin.SpinGlassOrder.PhysicalCalculus

open scoped Classical

namespace Parisi.Heat.Proofs

open MeasureTheory

instance standardNormal_isProbabilityMeasure : IsProbabilityMeasure SpinGlass.standardNormal := by
  unfold SpinGlass.standardNormal
  infer_instance

instance standardGaussianVector_isProbabilityMeasure (J : Type) [Fintype J] :
    IsProbabilityMeasure (SpinGlass.standardGaussianVector J) := by
  unfold SpinGlass.standardGaussianVector
  infer_instance

private theorem iid_toMeasure_eq (J : Type) [Fintype J] :
    (iid J).toMeasure = SpinGlass.standardGaussianVector J := by
  show Measure.infinitePi (fun _ : J => ProbabilityTheory.gaussianReal 0 1) =
    Measure.pi (fun _ : J => SpinGlass.standardNormal)
  exact Measure.infinitePi_eq_pi (fun _ : J => ProbabilityTheory.gaussianReal 0 1)

public theorem Split : Parisi.Heat.SplitStatement := by
  intro I _ i g hg
  rw [iid_toMeasure_eq I] at hg
  rw [iid_toMeasure_eq I, iid_toMeasure_eq (Parisi.Heat.Rest i)]
  have hsplit := SpinGlass.gaussianCoordinateSplit_preserving i
  have hG := hsplit.integrable_comp_of_integrable hg
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hG.prod_left_ae] with r hr
    exact hr
  · exact hG.integral_prod_right
  · exact (SpinGlass.integral_standardGaussianVector_split i g hg).symm

end Parisi.Heat.Proofs
