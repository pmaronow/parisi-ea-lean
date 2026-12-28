-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Assembly
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK001.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK002.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK003.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK004.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK005.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK006.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK007.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK008.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK009.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK010.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK011.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK012.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK013.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK014.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK015.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK016.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK017.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK018.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK019.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK020.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK021.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK022.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK023.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK024.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK025.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK026.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK027.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK028.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK029.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK030.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK031.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK032.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK033.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK034.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK035.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK036.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK037.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK038.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK039.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK040.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK041.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK042.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK043.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK044.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK045.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK046.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK047.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK048.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK049.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK050.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK051.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK052.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK053.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK054.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK055.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK056.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK057.Main

@[expose] public section

namespace SpinGlass.Close.GK

theorem closed : SpinGlass.BP.GRID0.GridKernel :=
  SpinGlass.BP.GK.assembly
    SpinGlass.W.GK001.main SpinGlass.W.GK002.main SpinGlass.W.GK003.main
    SpinGlass.W.GK004.main SpinGlass.W.GK005.main SpinGlass.W.GK006.main
    SpinGlass.W.GK007.main SpinGlass.W.GK008.main SpinGlass.W.GK009.main
    SpinGlass.W.GK010.main SpinGlass.W.GK011.main SpinGlass.W.GK012.main
    SpinGlass.W.GK013.main SpinGlass.W.GK014.main SpinGlass.W.GK015.main
    SpinGlass.W.GK016.main SpinGlass.W.GK017.main SpinGlass.W.GK018.main
    SpinGlass.W.GK019.main SpinGlass.W.GK020.main SpinGlass.W.GK021.main
    SpinGlass.W.GK022.main SpinGlass.W.GK023.main SpinGlass.W.GK024.main
    SpinGlass.W.GK025.main SpinGlass.W.GK026.main SpinGlass.W.GK027.main
    SpinGlass.W.GK028.main SpinGlass.W.GK029.main SpinGlass.W.GK030.main
    SpinGlass.W.GK031.main SpinGlass.W.GK032.main SpinGlass.W.GK033.main
    SpinGlass.W.GK034.main SpinGlass.W.GK035.main SpinGlass.W.GK036.main
    SpinGlass.W.GK037.main SpinGlass.W.GK038.main SpinGlass.W.GK039.main
    SpinGlass.W.GK040.main SpinGlass.W.GK041.main SpinGlass.W.GK042.main
    SpinGlass.W.GK043.main SpinGlass.W.GK044.main SpinGlass.W.GK045.main
    SpinGlass.W.GK046.main SpinGlass.W.GK047.main SpinGlass.W.GK048.main
    SpinGlass.W.GK049.main SpinGlass.W.GK050.main SpinGlass.W.GK051.main
    SpinGlass.W.GK052.main SpinGlass.W.GK053.main SpinGlass.W.GK054.main
    SpinGlass.W.GK055.main SpinGlass.W.GK056.main SpinGlass.W.GK057.main

end SpinGlass.Close.GK
