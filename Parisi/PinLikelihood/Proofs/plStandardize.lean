module
public import Parisi.PinLikelihood.Statements.Scalar

namespace Parisi.PinLikelihood.Proofs

private lemma sqrt_ratio_eq (g v : ℝ) (hg : 0 < g) :
    Real.sqrt (g / (g + v)) = Real.sqrt g / Real.sqrt (g + v) :=
  Real.sqrt_div hg.le (g + v)

private lemma exponent_eq (g v h y : ℝ) (hg : 0 < g) (hgv : 0 < g + v) :
    (Real.sqrt g * h) ^ 2 / (2 * g) - (Real.sqrt g * h + y) ^ 2 / (2 * (g + v)) =
      (h ^ 2 - (Real.sqrt g / Real.sqrt (g + v) * h + y / Real.sqrt (g + v)) ^ 2) / 2 := by
  have hs : Real.sqrt g ^ 2 = g := Real.sq_sqrt hg.le
  have ht : Real.sqrt (g + v) ^ 2 = g + v := Real.sq_sqrt hgv.le
  have e : Real.sqrt g / Real.sqrt (g + v) * h + y / Real.sqrt (g + v)
      = (Real.sqrt g * h + y) / Real.sqrt (g + v) := by ring
  have hg0 : g ≠ 0 := hg.ne'
  have hgv0 : g + v ≠ 0 := hgv.ne'
  rw [e, div_pow, ht, mul_pow, hs]
  field_simp

public theorem plStandardize : Parisi.plStandardizeStatement := by
  unfold Parisi.plStandardizeStatement
  intro g v hg hv h y
  have hgv : 0 < g + v := by linarith
  unfold Parisi.plSite Parisi.plAffine Parisi.plSlope
  rw [sqrt_ratio_eq g v hg, exponent_eq g v h y hg hgv]

end Parisi.PinLikelihood.Proofs
