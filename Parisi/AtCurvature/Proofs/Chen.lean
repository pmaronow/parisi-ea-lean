module
public import Parisi.AtCurvature.Statements.Threshold
public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.CHEN.Assembly
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.CHEN001.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.CHEN002.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.CHEN003.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.CHEN004.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.CHEN005.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.CHEN006.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.CHEN007.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.CHEN008.Main

namespace Parisi.AtCurvature.Proofs

public theorem Chen : Parisi.AtCurvature.ChenStatement := by
  intro p q hq hFix hAT μ hPair
  have hSuff : SpinGlass.BP.CHEN.Sufficiency :=
    SpinGlass.BP.CHEN.sufficiency
      SpinGlass.W.CHEN001.main SpinGlass.W.CHEN002.main
      SpinGlass.W.CHEN003.main SpinGlass.W.CHEN004.main
      SpinGlass.W.CHEN005.main SpinGlass.W.CHEN006.main
      SpinGlass.W.CHEN007.main SpinGlass.W.CHEN008.main
  exact hSuff p.t p.γ p.ht p.hγ q.val hq hFix hAT (Parisi.functional p) μ hPair

end Parisi.AtCurvature.Proofs
