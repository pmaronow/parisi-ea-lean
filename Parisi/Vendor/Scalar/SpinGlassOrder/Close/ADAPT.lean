-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.ADAPT.Assembly
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.ADAPT001.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.ADAPT002.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.ADAPT003.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.ADAPT004.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.ADAPT005.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.ADAPT006.Main

@[expose] public section

namespace SpinGlass.Close.ADAPT

theorem closed : SpinGlass.Internal.FixedFieldParisiStrict ∧ ∀ t : ℝ, 0 < t → ∃ U, SpinGlass.IsFixedFieldGridExtension t U :=
  SpinGlass.BP.ADAPT.assembly
    SpinGlass.W.ADAPT001.main SpinGlass.W.ADAPT002.main SpinGlass.W.ADAPT003.main
    SpinGlass.W.ADAPT004.main SpinGlass.W.ADAPT005.main SpinGlass.W.ADAPT006.main

end SpinGlass.Close.ADAPT
