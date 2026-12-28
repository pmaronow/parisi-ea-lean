module
public import Parisi.Sensitivity.Statements.Path

namespace Parisi.Sensitivity.Proofs

open MeasureTheory

private theorem quad_integral_nonneg {α : Type} [MeasurableSpace α] (μ : Measure α)
    (F G H : α → ℝ) (hF : Integrable F μ) (hG : Integrable G μ) (hH : Integrable H μ)
    (x : ℝ) (hpos : ∀ z, 0 ≤ F z * (x * x) + (2 * G z) * x + H z) :
    0 ≤ (∫ z, F z ∂μ) * (x * x) + (2 * ∫ z, G z ∂μ) * x + ∫ z, H z ∂μ := by
  have h1 : Integrable (fun z => F z * (x * x)) μ := hF.mul_const (x * x)
  have h2 : Integrable (fun z => 2 * G z * x) μ := (hG.const_mul 2).mul_const x
  have h3 : Integrable (fun z => F z * (x * x) + 2 * G z * x) μ := h1.add h2
  have e : ∫ z, (F z * (x * x) + 2 * G z * x + H z) ∂μ
      = (∫ z, F z ∂μ) * (x * x) + (2 * ∫ z, G z ∂μ) * x + ∫ z, H z ∂μ := by
    rw [integral_add h3 hH, integral_add h1 h2, integral_mul_const, integral_mul_const,
      integral_const_mul]
  have hnn : (0 : α → ℝ) ≤ fun z => F z * (x * x) + 2 * G z * x + H z := fun z => hpos z
  have h : 0 ≤ ∫ z, (F z * (x * x) + 2 * G z * x + H z) ∂μ := integral_nonneg hnn
  rw [e] at h
  exact h

public theorem SensCSStep : Parisi.SensCSStepStatement := by
  refine fun hW hP hR hV V _ _ a L M f g hf hg => ?_
  have hff : Integrable (sensCov a f f) (sensNoise V) := (hR V a L L f f hf hf).2.1
  have hfg : Integrable (sensCov a f g) (sensNoise V) := (hR V a L M f g hf hg).2.1
  have hgg : Integrable (sensCov a g g) (sensNoise V) := (hR V a M M g g hg hg).2.1
  have key : ∀ x : ℝ,
      0 ≤ sensECov a f f * (x * x) + (2 * sensECov a f g) * x + sensECov a g g :=
    fun x => quad_integral_nonneg (sensNoise V) (sensCov a f f) (sensCov a f g)
      (sensCov a g g) hff hfg hgg x (fun z => hP hW V a z f g x)
  have hdisc := discrim_le_zero key
  unfold discrim at hdisc
  have hC : 0 ≤ sensECov a g g := by
    have h0 := key 0
    simpa using h0
  have hA : sensECov a f f ≤ L ^ 2 := hV V a L f hf
  have hB : sensECov a g g ≤ M ^ 2 := hV V a M g hg
  have hsq : sensECov a f g ^ 2 ≤ L ^ 2 * M ^ 2 := by
    have h1 : sensECov a f g ^ 2 ≤ sensECov a f f * sensECov a g g := by
      nlinarith [hdisc]
    have h2 : sensECov a f f * sensECov a g g ≤ L ^ 2 * M ^ 2 :=
      calc sensECov a f f * sensECov a g g ≤ L ^ 2 * sensECov a g g :=
            mul_le_mul_of_nonneg_right hA hC
        _ ≤ L ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left hB (sq_nonneg L)
    linarith
  have hLM : 0 ≤ L * M := mul_nonneg hf.1 hg.1
  have hsq' : |sensECov a f g| ^ 2 ≤ (L * M) ^ 2 := by
    rw [sq_abs, mul_pow]
    exact hsq
  nlinarith [abs_nonneg (sensECov a f g), hsq', hLM]

end Parisi.Sensitivity.Proofs
