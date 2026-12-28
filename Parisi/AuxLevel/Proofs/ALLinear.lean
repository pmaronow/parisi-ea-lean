module
public import Parisi.AuxLevel.Statements.Gaussian

namespace Parisi.AuxLevel.Proofs

open MeasureTheory
open Parisi Parisi.Spatial

private lemma alLinear_spinSum_integrable (p : Parameters) (d : Dim) (L : Side)
    (F : ALTest d L) (hF : alInt p F) :
    Integrable (fun z : Inputs d L → ℝ =>
        ∑ σ : Spin (Torus d L), Real.exp (pathLog p 1 z σ) * F z σ)
      (iid (Inputs d L)).toMeasure :=
  integrable_finsetSum _ (fun σ _ => hF σ)

private lemma alLinear_pointwise (p : Parameters) (d : Dim) (L : Side)
    (F G H : ALTest d L) (a b c : ℝ) (z : Inputs d L → ℝ) :
    (∑ σ : Spin (Torus d L), Real.exp (pathLog p 1 z σ) *
        (a * F z σ + b * G z σ + c * H z σ)) =
      a * (∑ σ : Spin (Torus d L), Real.exp (pathLog p 1 z σ) * F z σ) +
        b * (∑ σ : Spin (Torus d L), Real.exp (pathLog p 1 z σ) * G z σ) +
        c * (∑ σ : Spin (Torus d L), Real.exp (pathLog p 1 z σ) * H z σ) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ _ => by ring

public theorem ALLinear : Parisi.ALLinearStatement := by
  intro p d L F G H hF hG hH a b c
  unfold pathMean
  simp only [alLinear_pointwise p d L F G H a b c]
  have iF := alLinear_spinSum_integrable p d L F hF
  have iG := alLinear_spinSum_integrable p d L G hG
  have iH := alLinear_spinSum_integrable p d L H hH
  have hA := iF.const_mul a
  have hB := iG.const_mul b
  have hC := iH.const_mul c
  have h1 : ∫ z, (a * (∑ σ : Spin (Torus d L), Real.exp (pathLog p 1 z σ) * F z σ) +
        b * (∑ σ : Spin (Torus d L), Real.exp (pathLog p 1 z σ) * G z σ)) +
        c * (∑ σ : Spin (Torus d L), Real.exp (pathLog p 1 z σ) * H z σ)
          ∂(iid (Inputs d L)).toMeasure =
      (∫ z, a * (∑ σ : Spin (Torus d L), Real.exp (pathLog p 1 z σ) * F z σ) +
          b * (∑ σ : Spin (Torus d L), Real.exp (pathLog p 1 z σ) * G z σ)
          ∂(iid (Inputs d L)).toMeasure) +
        ∫ z, c * (∑ σ : Spin (Torus d L), Real.exp (pathLog p 1 z σ) * H z σ)
          ∂(iid (Inputs d L)).toMeasure :=
    integral_add (hA.add hB) hC
  have h2 : ∫ z, a * (∑ σ : Spin (Torus d L), Real.exp (pathLog p 1 z σ) * F z σ) +
        b * (∑ σ : Spin (Torus d L), Real.exp (pathLog p 1 z σ) * G z σ)
          ∂(iid (Inputs d L)).toMeasure =
      (∫ z, a * (∑ σ : Spin (Torus d L), Real.exp (pathLog p 1 z σ) * F z σ)
          ∂(iid (Inputs d L)).toMeasure) +
        ∫ z, b * (∑ σ : Spin (Torus d L), Real.exp (pathLog p 1 z σ) * G z σ)
          ∂(iid (Inputs d L)).toMeasure :=
    integral_add hA hB
  rw [h1, h2, integral_const_mul, integral_const_mul, integral_const_mul]

end Parisi.AuxLevel.Proofs
