-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements
public import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarGaussianSemigroup

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK027

open MeasureTheory Set

theorem main : SpinGlass.BP.GK.GridCDFConstant := by
  intro ν levels hlev l m hlm hno
  apply SpinGlass.cumulative_eq_of_no_mass_between ν l m hlm

  have hae : (ν : Measure (Icc (0 : ℝ) 1)) {x | ¬ ((x : ℝ) ∈ levels)} = 0 :=
    ae_iff.1 hlev.2.2.2
  refine measure_mono_null (fun x hx ↦ ?_) hae
  show ¬ ((x : ℝ) ∈ levels)
  intro hmem
  obtain ⟨hlx, hxm⟩ := hx
  exact hno x hmem ⟨hlx, hxm⟩

end SpinGlass.W.GK027
