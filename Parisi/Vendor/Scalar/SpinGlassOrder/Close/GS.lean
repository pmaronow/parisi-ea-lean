-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Assembly
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS001.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS002.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS003.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS004.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS005.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS006.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS007.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS008.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS009.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS010.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS011.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS012.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS013.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS014.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS015.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS016.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS017.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS018.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS019.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS020.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS021.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS022.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS023.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS024.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS025.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS026.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS027.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS028.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS029.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS030.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS031.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS032.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS033.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS034.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS035.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS036.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GS037.Main

@[expose] public section

namespace SpinGlass.Close.GS

theorem closed : SpinGlass.BP.GRID0.GridStationarity :=
  SpinGlass.BP.GS.assembly
    SpinGlass.W.GS001.main SpinGlass.W.GS002.main SpinGlass.W.GS003.main
    SpinGlass.W.GS004.main SpinGlass.W.GS005.main SpinGlass.W.GS006.main
    SpinGlass.W.GS007.main SpinGlass.W.GS008.main SpinGlass.W.GS009.main
    SpinGlass.W.GS010.main SpinGlass.W.GS011.main SpinGlass.W.GS012.main
    SpinGlass.W.GS013.main SpinGlass.W.GS014.main SpinGlass.W.GS015.main
    SpinGlass.W.GS016.main SpinGlass.W.GS017.main SpinGlass.W.GS018.main
    SpinGlass.W.GS019.main SpinGlass.W.GS020.main SpinGlass.W.GS021.main
    SpinGlass.W.GS022.main SpinGlass.W.GS023.main SpinGlass.W.GS024.main
    SpinGlass.W.GS025.main SpinGlass.W.GS026.main SpinGlass.W.GS027.main
    SpinGlass.W.GS028.main SpinGlass.W.GS029.main SpinGlass.W.GS030.main
    SpinGlass.W.GS031.main SpinGlass.W.GS032.main SpinGlass.W.GS033.main
    SpinGlass.W.GS034.main SpinGlass.W.GS035.main SpinGlass.W.GS036.main
    SpinGlass.W.GS037.main

end SpinGlass.Close.GS
