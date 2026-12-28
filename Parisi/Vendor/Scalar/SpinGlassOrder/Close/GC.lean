-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Assembly
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC001.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC002.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC003.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC004.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC005.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC006.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC007.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC008.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC009.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC010.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC011.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC012.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC013.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC014.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC015.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC016.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC017.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC018.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC019.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC020.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC021.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC022.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC023.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC024.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC025.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC026.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC027.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC028.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC029.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC030.Main

@[expose] public section

namespace SpinGlass.Close.GC

theorem closed : SpinGlass.BP.GRID0.GridCovariance :=
  SpinGlass.BP.GC.assembly
    SpinGlass.W.GC001.main SpinGlass.W.GC002.main SpinGlass.W.GC003.main
    SpinGlass.W.GC004.main SpinGlass.W.GC005.main SpinGlass.W.GC006.main
    SpinGlass.W.GC007.main SpinGlass.W.GC008.main SpinGlass.W.GC009.main
    SpinGlass.W.GC010.main SpinGlass.W.GC011.main SpinGlass.W.GC012.main
    SpinGlass.W.GC013.main SpinGlass.W.GC014.main SpinGlass.W.GC015.main
    SpinGlass.W.GC016.main SpinGlass.W.GC017.main SpinGlass.W.GC018.main
    SpinGlass.W.GC019.main SpinGlass.W.GC020.main SpinGlass.W.GC021.main
    SpinGlass.W.GC022.main SpinGlass.W.GC023.main SpinGlass.W.GC024.main
    SpinGlass.W.GC025.main SpinGlass.W.GC026.main SpinGlass.W.GC027.main
    SpinGlass.W.GC028.main SpinGlass.W.GC029.main SpinGlass.W.GC030.main

end SpinGlass.Close.GC
