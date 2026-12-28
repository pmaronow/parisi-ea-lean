module
public import Parisi.PinRemoval.Statements.Finite

namespace Parisi.PinRemoval.Proofs

open MeasureTheory

private lemma integral_const_six (I : Type) (R : ℝ) :
    ∫ _z, 6 * R ∂(Parisi.iid I).toMeasure = 6 * R := by
  simp

private lemma abs_integral_le_six (I : Type) (G : (I → ℝ) → ℝ) (R : ℝ)
    (hG : Integrable G (Parisi.iid I).toMeasure) (hb : ∀ z, |G z| ≤ 6 * R) :
    |∫ z, G z ∂(Parisi.iid I).toMeasure| ≤ 6 * R := by
  calc |∫ z, G z ∂(Parisi.iid I).toMeasure|
      ≤ ∫ z, |G z| ∂(Parisi.iid I).toMeasure := abs_integral_le_integral_abs
    _ ≤ ∫ _z, 6 * R ∂(Parisi.iid I).toMeasure :=
        integral_mono hG.abs (integrable_const _) (fun z => hb z)
    _ = 6 * R := integral_const_six I R

public theorem pinRemovalHalf : Parisi.pinRemovalHalfStatement := by
  intro I G R hG hb
  have h := abs_integral_le_six I G R hG hb
  have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [abs_mul, hhalf]
  linarith

end Parisi.PinRemoval.Proofs
