module
public import Parisi.Gaussian.Statements.Analysis
public import Parisi.Vendor.Inventory.GaussianParts

namespace Parisi.Gaussian.Proofs

public theorem GaussianSteinAdapter : Parisi.GaussianSteinAdapterStatement := by
  unfold Parisi.GaussianSteinAdapterStatement
  intro f g hd hf hg hxf
  unfold Parisi.standard at hf hg hxf ⊢
  have h := Parisi.Inventory.gaussianParts (m := 0) (v := 1) (f := f) (g := g) hd hf hg
    (by simpa only [sub_zero] using hxf)
  simpa only [sub_zero, NNReal.coe_one, one_mul] using h

end Parisi.Gaussian.Proofs
