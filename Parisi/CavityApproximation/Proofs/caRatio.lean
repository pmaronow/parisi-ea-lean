module
public import Parisi.CavityApproximation.Statements.Moments

namespace Parisi.CavityApproximation.Proofs

private lemma cosh_add_expand (h x : ℝ) :
    Real.cosh (h + x)
      = (Real.exp h * Real.exp x + Real.exp (-h) * Real.exp (-x)) / 2 := by
  rw [Real.cosh_eq, neg_add, Real.exp_add, Real.exp_add]

private lemma caRatio_lower (h x : ℝ) :
    Real.exp (-|x|) * Real.cosh h ≤ Real.cosh (h + x) := by
  rw [cosh_add_expand, Real.cosh_eq]
  have hx1 : Real.exp (-|x|) ≤ Real.exp x :=
    Real.exp_le_exp.mpr (neg_abs_le x)
  have hx2 : Real.exp (-|x|) ≤ Real.exp (-x) :=
    Real.exp_le_exp.mpr (neg_le_neg (le_abs_self x))
  have hh1 : 0 ≤ Real.exp h := (Real.exp_pos h).le
  have hh2 : 0 ≤ Real.exp (-h) := (Real.exp_pos (-h)).le
  have A : Real.exp h * Real.exp (-|x|) ≤ Real.exp h * Real.exp x :=
    mul_le_mul_of_nonneg_left hx1 hh1
  have B : Real.exp (-h) * Real.exp (-|x|) ≤ Real.exp (-h) * Real.exp (-x) :=
    mul_le_mul_of_nonneg_left hx2 hh2
  linarith

private lemma caRatio_upper (h x : ℝ) :
    Real.cosh (h + x) ≤ Real.exp |x| * Real.cosh h := by
  rw [cosh_add_expand, Real.cosh_eq]
  have hy1 : Real.exp x ≤ Real.exp |x| :=
    Real.exp_le_exp.mpr (le_abs_self x)
  have hy2 : Real.exp (-x) ≤ Real.exp |x| :=
    Real.exp_le_exp.mpr (neg_le_abs x)
  have hh1 : 0 ≤ Real.exp h := (Real.exp_pos h).le
  have hh2 : 0 ≤ Real.exp (-h) := (Real.exp_pos (-h)).le
  have C : Real.exp h * Real.exp x ≤ Real.exp h * Real.exp |x| :=
    mul_le_mul_of_nonneg_left hy1 hh1
  have D : Real.exp (-h) * Real.exp (-x) ≤ Real.exp (-h) * Real.exp |x| :=
    mul_le_mul_of_nonneg_left hy2 hh2
  linarith

public theorem caRatio : Parisi.caRatioStatement := by
  intro h x
  unfold Parisi.caU
  have hc : 0 < Real.cosh h := Real.cosh_pos h
  constructor
  · rw [le_div_iff₀ hc]
    exact caRatio_lower h x
  · rw [div_le_iff₀ hc]
    exact caRatio_upper h x

end Parisi.CavityApproximation.Proofs
