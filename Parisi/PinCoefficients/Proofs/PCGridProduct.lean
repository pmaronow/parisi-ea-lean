module
public import Parisi.PinCoefficients.Statements.Grid

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory

private theorem integrable_congr_pt {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (h : ∀ x, f x = g x) (hf : Integrable f μ) : Integrable g μ :=
  hf.congr (ae_of_all μ h)

private theorem integral_congr_pt {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (h : ∀ x, f x = g x) :
    ∫ x, f x ∂μ = ∫ x, g x ∂μ :=
  integral_congr_ae (ae_of_all μ h)

private theorem rpow_eight_eq (x : ℝ) : Real.rpow x 8 = x ^ 8 :=
  Real.rpow_ofNat x 8

private theorem sq_four_eq (x : ℝ) : (x ^ 4) ^ 2 = x ^ 8 := by ring

private theorem sq_two_eq (x : ℝ) : (x ^ 2) ^ 2 = x ^ 4 := by ring

private theorem sq_two_mul_eq (x y : ℝ) : (x ^ 2 * y ^ 2) ^ 2 = x ^ 4 * y ^ 4 := by ring

private theorem prod_sq_eq (a u w : ℝ) :
    (a * (u * w)) ^ 2 = w ^ 2 * (u ^ 2 * a ^ 2) := by ring

private theorem step_uA {X : Type} [MeasurableSpace X] {μ : Measure X}
    (hC : Parisi.PC.gridCauchy μ) {U A : X → ℝ}
    (hU : Measurable U) (hA : Measurable A)
    (hU8 : Integrable (fun z => U z ^ 8) μ) (hA8 : Integrable (fun z => A z ^ 8) μ) :
    Integrable (fun z => U z ^ 4 * A z ^ 4) μ ∧
      ∫ z, U z ^ 4 * A z ^ 4 ∂μ ≤
        Real.sqrt (∫ z, U z ^ 8 ∂μ) * Real.sqrt (∫ z, A z ^ 8 ∂μ) := by
  have hf1 : Integrable (fun z => (U z ^ 4) ^ 2) μ :=
    integrable_congr_pt (fun z => (sq_four_eq (U z)).symm) hU8
  have hf2 : Integrable (fun z => (A z ^ 4) ^ 2) μ :=
    integrable_congr_pt (fun z => (sq_four_eq (A z)).symm) hA8
  have h : Integrable (fun z => U z ^ 4 * A z ^ 4) μ ∧
      ∫ z, U z ^ 4 * A z ^ 4 ∂μ ≤
        Real.sqrt (∫ z, (U z ^ 4) ^ 2 ∂μ) * Real.sqrt (∫ z, (A z ^ 4) ^ 2 ∂μ) :=
    hC (fun z => U z ^ 4) (fun z => A z ^ 4) (hU.pow_const 4) (hA.pow_const 4)
      (fun z => (by positivity : (0:ℝ) ≤ U z ^ 4))
      (fun z => (by positivity : (0:ℝ) ≤ A z ^ 4)) hf1 hf2
  have e1 : ∫ z, (U z ^ 4) ^ 2 ∂μ = ∫ z, U z ^ 8 ∂μ :=
    integral_congr_pt (fun z => sq_four_eq (U z))
  have e2 : ∫ z, (A z ^ 4) ^ 2 ∂μ = ∫ z, A z ^ 8 ∂μ :=
    integral_congr_pt (fun z => sq_four_eq (A z))
  rw [e1, e2] at h
  exact h

private theorem step_wua {X : Type} [MeasurableSpace X] {μ : Measure X}
    (hC : Parisi.PC.gridCauchy μ) {W U A : X → ℝ}
    (hW : Measurable W) (hU : Measurable U) (hA : Measurable A)
    (hW4 : Integrable (fun z => W z ^ 4) μ)
    (hUA4 : Integrable (fun z => U z ^ 4 * A z ^ 4) μ) :
    Integrable (fun z => W z ^ 2 * (U z ^ 2 * A z ^ 2)) μ ∧
      ∫ z, W z ^ 2 * (U z ^ 2 * A z ^ 2) ∂μ ≤
        Real.sqrt (∫ z, W z ^ 4 ∂μ) * Real.sqrt (∫ z, U z ^ 4 * A z ^ 4 ∂μ) := by
  have hf1 : Integrable (fun z => (W z ^ 2) ^ 2) μ :=
    integrable_congr_pt (fun z => (sq_two_eq (W z)).symm) hW4
  have hf2 : Integrable (fun z => (U z ^ 2 * A z ^ 2) ^ 2) μ :=
    integrable_congr_pt (fun z => (sq_two_mul_eq (U z) (A z)).symm) hUA4
  have h : Integrable (fun z => W z ^ 2 * (U z ^ 2 * A z ^ 2)) μ ∧
      ∫ z, W z ^ 2 * (U z ^ 2 * A z ^ 2) ∂μ ≤
        Real.sqrt (∫ z, (W z ^ 2) ^ 2 ∂μ) * Real.sqrt (∫ z, (U z ^ 2 * A z ^ 2) ^ 2 ∂μ) :=
    hC (fun z => W z ^ 2) (fun z => U z ^ 2 * A z ^ 2) (hW.pow_const 2)
      ((hU.pow_const 2).mul (hA.pow_const 2))
      (fun z => (by positivity : (0:ℝ) ≤ W z ^ 2))
      (fun z => (by positivity : (0:ℝ) ≤ U z ^ 2 * A z ^ 2)) hf1 hf2
  have e3 : ∫ z, (W z ^ 2) ^ 2 ∂μ = ∫ z, W z ^ 4 ∂μ :=
    integral_congr_pt (fun z => sq_two_eq (W z))
  have e4 : ∫ z, (U z ^ 2 * A z ^ 2) ^ 2 ∂μ = ∫ z, U z ^ 4 * A z ^ 4 ∂μ :=
    integral_congr_pt (fun z => sq_two_mul_eq (U z) (A z))
  rw [e3, e4] at h
  exact h

public theorem PCGridProduct : Parisi.PCGridProductStatement := by
  intro X _ μ hC W U A hW hU hA hW4 hU8 hA8
  have hI : ∫ z, Real.rpow (U z) 8 ∂μ = ∫ z, U z ^ 8 ∂μ :=
    integral_congr_pt (fun z => rpow_eight_eq (U z))
  have hU8' : Integrable (fun z => U z ^ 8) μ :=
    integrable_congr_pt (fun z => rpow_eight_eq (U z)) hU8
  obtain ⟨hUA_int, hUA_le⟩ := step_uA hC hU hA hU8' hA8
  obtain ⟨hK_int, hK_le⟩ := step_wua hC hW hU hA hW4 hUA_int
  have hMeas : Measurable (fun z => A z * (U z * W z)) := hA.mul (hU.mul hW)
  have hPint : Integrable (fun z => (A z * (U z * W z)) ^ 2) μ :=
    integrable_congr_pt (fun z => (prod_sq_eq (A z) (U z) (W z)).symm) hK_int
  have hPsq : ∫ z, (A z * (U z * W z)) ^ 2 ∂μ = ∫ z, W z ^ 2 * (U z ^ 2 * A z ^ 2) ∂μ :=
    integral_congr_pt (fun z => prod_sq_eq (A z) (U z) (W z))
  show Measurable (fun z => A z * (U z * W z)) ∧
      Integrable (fun z => (A z * (U z * W z)) ^ 2) μ ∧
      Real.sqrt (∫ z, (A z * (U z * W z)) ^ 2 ∂μ) ≤
        Parisi.PC.gridRoot (∫ z, W z ^ 4 ∂μ) (∫ z, Real.rpow (U z) 8 ∂μ)
          (∫ z, A z ^ 8 ∂μ)
  refine ⟨hMeas, hPint, ?_⟩
  rw [hI, hPsq]
  unfold Parisi.PC.gridRoot
  exact Real.sqrt_le_sqrt
    (le_trans hK_le
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hUA_le) (Real.sqrt_nonneg _)))

end Parisi.PinCoefficients.Proofs
