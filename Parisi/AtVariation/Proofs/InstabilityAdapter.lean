module
public import Parisi.AtVariation.Statements.Instability
public import Parisi.AtFixedPoint.Proofs.FieldAverage
public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.REMP.Assembly
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.REMP001.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.REMP002.Main

namespace Parisi.AtVariation.Proofs

public theorem InstabilityAdapter : Parisi.AtVariation.InstabilityAdapterStatement := by
  intro p q hq hgt ν hPair
  have hRS := SpinGlass.BP.REMP.replicaSymmetricFixedPoint
    SpinGlass.W.REMP001.main SpinGlass.W.REMP002.main
  have hField := Parisi.AtFixedPoint.Proofs.FieldAverage p q
  have hfix : q.val = SpinGlass.BP.WIT.tanhSquareAverage (p.γ + p.t * q.val) :=
    hq.2.trans hField.2.2.symm
  exact SpinGlass.BP.REMP.positiveFieldInstability hRS p.t p.γ p.ht p.hγ q.val hq.1 hfix hgt
    (Parisi.functional p) ν hPair

end Parisi.AtVariation.Proofs
