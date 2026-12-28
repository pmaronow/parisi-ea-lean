-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.WIT.Statements

@[expose] public section

namespace SpinGlass.W.WIT011

open MeasureTheory Set ProbabilityTheory

theorem main : SpinGlass.BP.WIT.GaussianSmallWindow := by
  intro R hR hR1
  have hnonneg : 0 ≤ ∫ x in Icc (-R) R, gaussianPDFReal 0 1 x :=
    setIntegral_nonneg measurableSet_Icc fun x _ => gaussianPDFReal_nonneg 0 1 x
  have hmass : SpinGlass.standardNormal.real (Icc (-R) R) =
      ∫ x in Icc (-R) R, gaussianPDFReal 0 1 x := by
    unfold SpinGlass.standardNormal
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal hnonneg]
  have hdens : ∀ x : ℝ, gaussianPDFReal 0 1 x = Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by
    intro x
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, div_eq_inv_mul]
  have hbound : ∀ x ∈ Icc (-R) R,
      Real.exp (-(1 / 2 : ℝ)) / Real.sqrt (2 * Real.pi) ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hx
    have hsq : x ^ 2 ≤ 1 := by
      have hx1 : -1 ≤ x := by linarith
      have hx2 : x ≤ 1 := by linarith
      nlinarith
    rw [hdens]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply Real.exp_le_exp.mpr
    linarith
  have hcont : Continuous (fun x : ℝ => gaussianPDFReal 0 1 x) := by
    simp only [hdens]
    fun_prop
  have hint : IntegrableOn (fun x : ℝ => gaussianPDFReal 0 1 x) (Icc (-R) R) :=
    hcont.integrableOn_Icc
  have hconst : IntegrableOn (fun _ : ℝ => Real.exp (-(1 / 2 : ℝ)) / Real.sqrt (2 * Real.pi))
      (Icc (-R) R) := integrableOn_const (by simp)
  have hle := setIntegral_mono_on hconst hint measurableSet_Icc hbound
  rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul] at hle
  rw [hmass]
  have hlen : max (R - -R) 0 = 2 * R := by
    rw [max_eq_left (by linarith)]
    ring
  rw [hlen] at hle
  linarith

end SpinGlass.W.WIT011
