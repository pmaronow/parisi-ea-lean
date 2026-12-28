-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.ADAPT.Statements
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section

namespace SpinGlass.W.ADAPT002

open MeasureTheory Set

theorem main : SpinGlass.BP.ADAPT.TrialGridFiniteSupport := by
  intro η levels hgrid

  have hfin : (Subtype.val ⁻¹' (levels.toFinset : Set ℝ) : Set (Set.Icc (0 : ℝ) 1)).Finite :=
    Set.Finite.preimage Subtype.val_injective.injOn levels.toFinset.finite_toSet
  have hclosed : IsClosed (Subtype.val ⁻¹' (levels.toFinset : Set ℝ) :
      Set (Set.Icc (0 : ℝ) 1)) :=
    hfin.isClosed

  have hae : Subtype.val ⁻¹' (levels.toFinset : Set ℝ) ∈ MeasureTheory.ae
      ((η : Measure (Set.Icc (0 : ℝ) 1))) := by
    filter_upwards [hgrid.2.2.2] with x hx
    simpa only [Set.mem_preimage, Finset.mem_coe, List.mem_toFinset] using hx
  exact hfin.subset (Measure.support_subset_of_isClosed hclosed hae)

end SpinGlass.W.ADAPT002
