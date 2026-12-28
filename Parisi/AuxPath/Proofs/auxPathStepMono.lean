module
public import Parisi.AuxPath.Statements.Moments

namespace Parisi.AuxPath.Proofs

private theorem weighted_mono {A : Type} [MeasurableSpace A]
    (μ : MeasureTheory.Measure A) (K f g : A → ℝ) (a : ℝ)
    (hK : ∀ y, 0 ≤ K y)
    (hf : MeasureTheory.Integrable (fun y => K y * f y) μ)
    (hg : MeasureTheory.Integrable (fun y => K y * g y) μ)
    (hfg : ∀ y, a * f y ≤ g y) :
    a * ∫ y, K y * f y ∂μ ≤ ∫ y, K y * g y ∂μ := by
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_mono (hf.const_mul a) hg
  intro y
  show a * (K y * f y) ≤ K y * g y
  have h1 : K y * (a * f y) ≤ K y * g y := mul_le_mul_of_nonneg_left (hfg y) (hK y)
  calc a * (K y * f y) = K y * (a * f y) := by ring
    _ ≤ K y * g y := h1

public theorem auxPathStepMono : Parisi.auxPathStepMonoStatement := by
  unfold Parisi.auxPathStepMonoStatement
  intro hN hS hT d L han H j hj x a f g hf hg hC hfg
  obtain ⟨C, hC⟩ := hC

  have hnorm := (hS hN d L han H 1 j hj x).2.2.2.1

  have hIf := (hT _ _ _ _ hnorm f C hf (fun y => (hC y).1)).1
  have hIg := (hT _ _ _ _ hnorm g C hg (fun y => (hC y).2)).1
  unfold Parisi.AuxPath.step Parisi.AuxPath.tilt
  exact weighted_mono _ _ f g a (fun y => Real.exp_nonneg _) hIf hIg hfg

end Parisi.AuxPath.Proofs
