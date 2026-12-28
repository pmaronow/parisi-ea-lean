module
public import Parisi.AuxPath.Statements.Moments

namespace Parisi.AuxPath.Proofs

open MeasureTheory
open Parisi.AuxPath

private lemma abs_sq_le_of_abs_le {x b : ℝ} (hb : 0 ≤ b) (h : |x| ≤ b) :
    |x ^ 2| ≤ b ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg x)]
  have h0 : 0 ≤ |x| := abs_nonneg x
  have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rw [hsq]
  nlinarith

private lemma tilt_add_sq_eq {A : Type} [MeasurableSpace A] (μ : Law A) (a : ℝ)
    (f g h : A → ℝ)
    (hI1 : Integrable (fun y => Real.exp (a * (f y - logMean μ a f)) * h y) μ.toMeasure)
    (hI2 : Integrable (fun y => Real.exp (a * (f y - logMean μ a f)) * g y ^ 2)
      μ.toMeasure) :
    tilt μ a f (fun y => h y + a * g y ^ 2) = tilt μ a f h + a * tilt μ a f (fun y => g y ^ 2) := by
  unfold tilt
  have hfun : (fun y => Real.exp (a * (f y - logMean μ a f)) * (h y + a * g y ^ 2)) =
      fun y => Real.exp (a * (f y - logMean μ a f)) * h y +
        a * (Real.exp (a * (f y - logMean μ a f)) * g y ^ 2) := by
    funext y
    ring
  rw [hfun, integral_add hI1 (hI2.const_mul a), integral_const_mul]

public theorem auxPathRateSum : Parisi.auxPathRateSumStatement := by
  intro hBounds A _ μ a b c f g h hfam hnorm
  obtain ⟨-, -, hb, -, -, hmeas, hjet⟩ := hfam
  have hgb : ∀ y, |g 0 y| ≤ b := fun y => (hjet y 0).2.2.1
  have hhc : ∀ y, |h 0 y| ≤ c := fun y => (hjet y 0).2.2.2
  have hsq : ∀ y, |g 0 y ^ 2| ≤ b ^ 2 := fun y => abs_sq_le_of_abs_le hb (hgb y)
  have hT := hBounds A μ a (f 0) hnorm
  have hI1 := (hT (h 0) c (hmeas 0).2.2 hhc).1
  have hI2 := (hT (fun y => g 0 y ^ 2) (b ^ 2) ((hmeas 0).2.1.pow_const 2) hsq).1
  have key := tilt_add_sq_eq μ a (f 0) (g 0) (h 0) hI1 hI2
  rw [key]
  unfold rate
  ring

end Parisi.AuxPath.Proofs
