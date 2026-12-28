module
public import Parisi.Concentration.Statements.Entropy

namespace Parisi.Concentration.Proofs

open MeasureTheory

private lemma abs_mul_bound {X : Type} (Z : X → ℝ) {B : ℝ} (hB : ∀ x, |Z x| ≤ B)
    (a : ℝ) (x : X) : |a * Z x| ≤ |a| * B := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg a)

private lemma tilt_bounds {X : Type} (Z : X → ℝ) {B : ℝ} (hB : ∀ x, |Z x| ≤ B)
    (a : ℝ) (x : X) :
    Real.exp (-(|a| * B)) ≤ Parisi.concTilt a Z x ∧
      Parisi.concTilt a Z x ≤ Real.exp (|a| * B) := by
  have h := abs_le.mp (abs_mul_bound Z hB a x)
  unfold Parisi.concTilt
  exact ⟨Real.exp_le_exp.mpr h.1, Real.exp_le_exp.mpr h.2⟩

private lemma tilt_mul_log_eq {X : Type} (Z : X → ℝ) (a : ℝ) :
    (fun x => Parisi.concTilt a Z x * Real.log (Parisi.concTilt a Z x)) =
      fun x => a * Z x * Parisi.concTilt a Z x := by
  funext x
  unfold Parisi.concTilt
  rw [Real.log_exp]
  ring

public theorem ConcTiltBounds : Parisi.ConcTiltBoundsStatement := by
  intro n Q Z hZc hZb a
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x, |Z x| ≤ B := hZb
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hpos : ∀ x, 0 < Parisi.concTilt a Z x := fun x => Real.exp_pos _
  have hcont : Continuous (Parisi.concTilt a Z) := by
    unfold Parisi.concTilt
    exact (continuous_const.mul hZc).rexp
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Parisi.concBounded
    exact ⟨Real.exp (|a| * B), fun x => by
      rw [abs_of_pos (hpos x)]
      exact (tilt_bounds Z hB a x).2⟩
  · exact ⟨Real.exp (-(|a| * B)), Real.exp_pos _, fun x => (tilt_bounds Z hB a x).1⟩
  · refine Integrable.mono' (integrable_const (Real.exp (|a| * B)))
      hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hpos x)]
    exact (tilt_bounds Z hB a x).2
  · rw [tilt_mul_log_eq Z a]
    refine Integrable.mono' (integrable_const (|a| * B * Real.exp (|a| * B)))
      ((continuous_const.mul hZc).mul hcont).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have key : |a * Z x * Parisi.concTilt a Z x| = |a * Z x| * Parisi.concTilt a Z x := by
      rw [abs_mul (a * Z x) (Parisi.concTilt a Z x), abs_of_pos (hpos x)]
    rw [Real.norm_eq_abs, key]
    exact mul_le_mul (abs_mul_bound Z hB a x) (tilt_bounds Z hB a x).2 (hpos x).le
      (mul_nonneg (abs_nonneg a) hB0)

end Parisi.Concentration.Proofs
