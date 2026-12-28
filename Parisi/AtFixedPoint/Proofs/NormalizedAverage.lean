module
public import Parisi.AtFixedPoint.Statements.Signs
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.REMP001.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.REMP002.Main

namespace Parisi.AtFixedPoint.Proofs

public theorem NormalizedAverage : Parisi.AtFixedPoint.NormalizedAverageAdapterStatement := by
  intro hField p s u hsu
  have hsu' : s.val ≤ u.val := hsu
  have hv : 0 < p.γ + p.t * s.val :=
    add_pos_of_pos_of_nonneg p.hγ (mul_nonneg p.ht.le s.property.1)
  have hvw : p.γ + p.t * s.val ≤ p.γ + p.t * u.val :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hsu' p.ht.le)
  have hw : 0 < p.γ + p.t * u.val := lt_of_lt_of_le hv hvw
  have key := SpinGlass.W.REMP002.main SpinGlass.W.REMP001.main
    (Set.mem_Ioi.mpr hv) (Set.mem_Ioi.mpr hw) hvw
  show (∫ z, Real.tanh (Parisi.fieldAt p u z) ^ 2 ∂Parisi.standard) /
      (p.γ + p.t * u.val) ≤
    (∫ z, Real.tanh (Parisi.fieldAt p s z) ^ 2 ∂Parisi.standard) /
      (p.γ + p.t * s.val)
  rw [← (hField p u).2.2, ← (hField p s).2.2]
  exact key

end Parisi.AtFixedPoint.Proofs
