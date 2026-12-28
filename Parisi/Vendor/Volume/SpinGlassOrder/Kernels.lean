-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.Model
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace SpinGlass

open Filter
open scoped BigOperators Topology

noncomputable section

def kernelSquareMass {α : Type*} (K : α → ℝ) : ℝ := ∑' z, (K z) ^ 2

end

end SpinGlass
