-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements
public import Parisi.Vendor.Spin.SpinGlassOrder.Specification
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section

namespace SpinGlass.W.GS030

open MeasureTheory Set

theorem main : SpinGlass.BP.GS.IntegralExponentialComparison := by
  intro h g a b rate hab hg0 hh hgh r hr
  have hg : IntervalIntegrable g volume a b := hg0
  have hr_uIcc : r ∈ uIcc a b := by rw [uIcc_of_le hab]; exact hr
  have hr_ab : a ≤ r ∧ r ≤ b := hr

  have hEac : AbsolutelyContinuousOnInterval (fun t : ℝ => Real.exp (rate * (t - a))) a b := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    fun_prop
  have hCac : AbsolutelyContinuousOnInterval (fun _ : ℝ => h a) a b :=
    ContDiffOn.absolutelyContinuousOnInterval (contDiffOn_const (c := h a))
  have hGac : AbsolutelyContinuousOnInterval (fun t : ℝ => ∫ s in a..t, g s) a b :=
    hg.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab)
  have hHac : AbsolutelyContinuousOnInterval (fun t : ℝ => h a - ∫ s in a..t, g s) a b :=
    hCac.sub hGac
  have hFac : AbsolutelyContinuousOnInterval
      (fun t : ℝ => Real.exp (rate * (t - a)) * (h a - ∫ s in a..t, g s)) a b :=
    hEac.mul hHac

  have hEd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (rate * (t - a)))
      (rate * Real.exp (rate * (t - a))) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => rate * (t - a)) (rate * 1) t :=
      ((hasDerivAt_id' t).sub_const a).const_mul rate
    convert h1.exp using 1
    ring
  have hGd : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt (fun t : ℝ => ∫ s in a..t, g s) (g t) t := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hg] with t ht hmem
    exact ht hmem a (left_mem_uIcc)
  have hFd : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt
      (fun t : ℝ => Real.exp (rate * (t - a)) * (h a - ∫ s in a..t, g s))
      (rate * Real.exp (rate * (t - a)) * (h a - ∫ s in a..t, g s) +
        Real.exp (rate * (t - a)) * (0 - g t)) t := by
    filter_upwards [hGd] with t ht hmem
    exact (hEd t).mul ((hasDerivAt_const t (h a)).sub (ht hmem))

  have hnonneg : ∀ t ∈ Icc a b,
      0 ≤ rate * Real.exp (rate * (t - a)) * (h a - ∫ s in a..t, g s) +
        Real.exp (rate * (t - a)) * (0 - g t) := by
    intro t ht
    rw [← hh t ht]
    have hpos : 0 ≤ Real.exp (rate * (t - a)) * (rate * h t - g t) :=
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hgh t ht))
    nlinarith [hpos]

  have hacr : AbsolutelyContinuousOnInterval
      (fun t : ℝ => Real.exp (rate * (t - a)) * (h a - ∫ s in a..t, g s)) a r :=
    AbsolutelyContinuousOnInterval.mono hFac (uIcc_subset_uIcc left_mem_uIcc hr_uIcc)
  have hFTC := AbsolutelyContinuousOnInterval.integral_deriv_eq_sub hacr
  have hnn : 0 ≤ ∫ x in a..r, deriv
      (fun t : ℝ => Real.exp (rate * (t - a)) * (h a - ∫ s in a..t, g s)) x := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hr_ab.1
    refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
    filter_upwards [hFd] with t ht hmem
    have htab : t ∈ uIcc a b := by
      rw [uIcc_of_le hab]; exact ⟨hmem.1, hmem.2.trans hr_ab.2⟩
    rw [(ht htab).deriv]
    exact hnonneg t ⟨hmem.1, hmem.2.trans hr_ab.2⟩
  have hlin := hFTC
  simp only [sub_self, mul_zero, Real.exp_zero, intervalIntegral.integral_same, one_mul,
    sub_zero] at hlin
  have hFr : Real.exp (rate * (r - a)) * (h a - ∫ s in a..r, g s) =
      Real.exp (rate * (r - a)) * h r := by
    rw [hh r hr]
  have hha : h a ≤ Real.exp (rate * (r - a)) * h r := by
    linarith [hlin, hFr, hnn]
  have hinv : Real.exp (-(rate * (r - a))) * Real.exp (rate * (r - a)) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp (-(rate * (r - a))) * h a
      ≤ Real.exp (-(rate * (r - a))) * (Real.exp (rate * (r - a)) * h r) :=
        mul_le_mul_of_nonneg_left hha (Real.exp_pos _).le
    _ = h r := by rw [← mul_assoc, hinv, one_mul]

end SpinGlass.W.GS030
