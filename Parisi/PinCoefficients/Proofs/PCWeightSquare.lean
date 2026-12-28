module
public import Parisi.PinCoefficients.Statements.Integration

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory
open Parisi

public theorem PCWeightSquare : Parisi.PCWeightSquareStatement := by
  unfold Parisi.PCWeightSquareStatement
  intro hCauchy hMoment p d L B W hW
  obtain ⟨hIW, hW4⟩ := hW
  obtain ⟨hWm, hWinv⟩ := hIW

  have hGC : PC.gridCauchy (iid (Features (Torus d L))).toMeasure :=
    hCauchy (Noise (Torus d L)) _

  have hWm2 : Measurable (fun z => W z ^ 2) := hWm.pow_const 2
  have hfun : (fun z => (W z ^ 2) ^ 2) = fun z => W z ^ 4 := funext fun z => by ring
  have hsq4 : Integrable (fun z => (W z ^ 2) ^ 2) (iid (Features (Torus d L))).toMeasure := by
    rw [hfun]; exact hW4

  have hW2int : Integrable (fun z => W z ^ 2) (iid (Features (Torus d L))).toMeasure := by
    refine Integrable.mono' (g := fun z => W z ^ 4 + 1) (hW4.add (integrable_const 1))
      hWm2.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    show ‖W z ^ 2‖ ≤ W z ^ 4 + 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (W z ^ 2 - 1), sq_nonneg (W z)]
  have hsq1 : Integrable (fun _ : Noise (Torus d L) => (1:ℝ) ^ 2)
      (iid (Features (Torus d L))).toMeasure := by
    simpa only [one_pow] using
      (integrable_const (1:ℝ) : Integrable (fun _ : Noise (Torus d L) => (1:ℝ))
        (iid (Features (Torus d L))).toMeasure)

  have e1 : ∫ z, W z ^ 2 ∂(iid (Features (Torus d L))).toMeasure =
      ∫ z, W z ^ 2 * 1 ∂(iid (Features (Torus d L))).toMeasure := by
    simp
  have e2 : ∫ z, (W z ^ 2) ^ 2 ∂(iid (Features (Torus d L))).toMeasure =
      ∫ z, W z ^ 4 ∂(iid (Features (Torus d L))).toMeasure := by
    rw [hfun]
  have e3 : ∫ z, (1:ℝ) ^ 2 ∂(iid (Features (Torus d L))).toMeasure = 1 := by
    simp
  have hmle : ∫ z, W z ^ 2 ∂(iid (Features (Torus d L))).toMeasure ≤
      Real.sqrt (∫ z, W z ^ 4 ∂(iid (Features (Torus d L))).toMeasure) := by
    have hCS := (hGC (fun z => W z ^ 2) (fun _ => 1) hWm2 measurable_const
      (fun z => sq_nonneg _) (fun _ => zero_le_one) hsq4 hsq1).2
    calc ∫ z, W z ^ 2 ∂(iid (Features (Torus d L))).toMeasure
        = ∫ z, W z ^ 2 * 1 ∂(iid (Features (Torus d L))).toMeasure := e1
      _ ≤ Real.sqrt (∫ z, (W z ^ 2) ^ 2 ∂(iid (Features (Torus d L))).toMeasure) *
            Real.sqrt (∫ z, (1:ℝ) ^ 2 ∂(iid (Features (Torus d L))).toMeasure) := hCS
      _ = Real.sqrt (∫ z, W z ^ 4 ∂(iid (Features (Torus d L))).toMeasure) := by
          rw [e2, e3, Real.sqrt_one, mul_one]

  have hW2inc : Parisi.Spatial.incidentWeight B (fun z => W z ^ 2) :=
    And.intro hWm2 (fun z w h => by
      show W z ^ 2 = W w ^ 2
      rw [hWinv z w h])
  have hmom := (hMoment p d L B).1 (fun z => W z ^ 2) hW2inc (fun z => sq_nonneg (W z)) hW2int
  have hEq : ∫ e, Spatial.likelihood p B e.1 * W e.1 ^ 2 ∂(Spatial.ambient d L) =
      ∫ z, W z ^ 2 ∂(iid (Features (Torus d L))).toMeasure := hmom.2
  have hx0 : 0 ≤ ∫ z, W z ^ 4 ∂(iid (Features (Torus d L))).toMeasure :=
    integral_nonneg fun z => by positivity
  refine ⟨hmom.1, ?_⟩
  rw [hEq]
  unfold Parisi.PC.fourth
  calc Real.sqrt (∫ z, W z ^ 2 ∂(iid (Features (Torus d L))).toMeasure)
      ≤ Real.sqrt (Real.sqrt (∫ z, W z ^ 4 ∂(iid (Features (Torus d L))).toMeasure)) :=
        Real.sqrt_le_sqrt hmle
    _ = (∫ z, W z ^ 4 ∂(iid (Features (Torus d L))).toMeasure) ^ (1/4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0]
        norm_num

end Parisi.PinCoefficients.Proofs
