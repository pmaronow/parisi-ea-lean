module
public import Parisi.Concavity.Statements.Calculus
public import Parisi.Vendor.Spin.SpinGlassOrder.AffineVarianceCalculus

namespace Parisi.Concavity.Proofs

open Local Set

public theorem CcAffineAdapter : Parisi.CcAffineAdapterStatement := by
  intro hp hv V _ _ h s w hh hs hw u hu
  have hpos : ∀ y ∈ Icc (0 : ℝ) 1,
      SpinGlass.affineVariances (Sum.elim h s) (Parisi.ccDirection s w) y ∈
        SpinGlass.varianceDomain (Features V) :=
    fun y hy => (hv V h s w).2 hh hs hw y hy
  have hd := SpinGlass.monomialPressure_hasDerivWithinAt_affine (Parisi.ccSites V)
    (Sum.elim h s) (Parisi.ccDirection s w) hu hpos
  refine hd.congr_of_mem ?_ hu
  intro r _
  rw [(hp V h (fun e => (1 - r) * s e + r * w e)).2, (hv V h s w).1 r]

end Parisi.Concavity.Proofs
