module
public import Parisi.AtFixedPoint.Statements.Signs

namespace Parisi.AtFixedPoint.Proofs

private theorem denom_pos_of_unitQ (p : Parameters) (s : UnitQ) :
    0 < p.γ + p.t * s.val :=
  add_pos_of_pos_of_nonneg p.hγ (mul_nonneg p.ht.le s.property.1)

public theorem StrictRatio : Parisi.AtFixedPoint.StrictRatioStatement := by
  unfold Parisi.AtFixedPoint.StrictRatioStatement
  intro p s u hsu
  have h : s.val < u.val := hsu
  have hs : 0 < p.γ + p.t * s.val := denom_pos_of_unitQ p s
  have hu : 0 < p.γ + p.t * u.val := denom_pos_of_unitQ p u
  show s.val / (p.γ + p.t * s.val) < u.val / (p.γ + p.t * u.val)
  rw [div_lt_div_iff₀ hs hu]
  nlinarith only [mul_pos p.hγ (sub_pos.mpr h)]

end Parisi.AtFixedPoint.Proofs
