-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements

@[expose] public section

namespace SpinGlass.W.GS025

open Set MeasureTheory intervalIntegral

theorem main : SpinGlass.BP.GS.CellOverlapArea := by
  intro M S a b hab hS hM
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hM' : ∀ x ∈ uIcc a b, HasDerivWithinAt M (S x) (uIcc a b) x := by
    rw [huIcc]; exact hM
  have hMint : IntervalIntegrable M volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [huIcc]
    intro r hr
    exact (hM r hr).continuousWithinAt
  have hSint : IntervalIntegrable S volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [huIcc]; exact hS
  have hidint : IntervalIntegrable (fun r : ℝ => r) volume a b :=
    (continuous_id.intervalIntegrable a b)

  have hvb : ∀ x ∈ uIcc a b, HasDerivWithinAt (fun r : ℝ => b - r) (-1) (uIcc a b) x :=
    fun x _ => ((hasDerivAt_id x).const_sub b).hasDerivWithinAt

  have hva : ∀ x ∈ uIcc a b, HasDerivWithinAt (fun r : ℝ => r - a) 1 (uIcc a b) x :=
    fun x _ => ((hasDerivAt_id x).sub_const a).hasDerivWithinAt
  have hconst1 : IntervalIntegrable (fun _ : ℝ => (-1 : ℝ)) volume a b :=
    intervalIntegrable_const
  have hconst2 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b :=
    intervalIntegrable_const

  have h1 := integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hM' hvb hSint hconst1

  have h2 := integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hM' hva hSint hconst2

  have hid : ∫ r in a..b, r = (b ^ 2 - a ^ 2) / 2 := integral_id
  have hsub : ∫ r in a..b, (M r - r) = (∫ r in a..b, M r) - ∫ r in a..b, r :=
    integral_sub hMint hidint
  have hc : ∫ x in a..b, S x * (b - x) = ∫ x in a..b, (b - x) * S x := by
    congr 1; funext x; ring
  have hc2 : ∫ x in a..b, S x * (x - a) = ∫ x in a..b, (x - a) * S x := by
    congr 1; funext x; ring
  simp only [mul_neg, mul_one, intervalIntegral.integral_neg, sub_self, mul_zero, zero_sub, sub_zero] at h1 h2
  constructor
  · rw [hsub, hid]
    rw [hc] at h1
    linarith [h1]
  · rw [hsub, hid]
    rw [hc2] at h2
    linarith [h2]

end SpinGlass.W.GS025
