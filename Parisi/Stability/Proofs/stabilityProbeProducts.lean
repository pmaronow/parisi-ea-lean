module
public import Parisi.Stability.Statements.Probe

namespace Parisi.Stability.Proofs

open MeasureTheory Filter

private lemma integrable_mul_of_bounded {μ : Measure ℝ} [IsFiniteMeasure μ] {ψ d : ℝ → ℝ}
    (hψc : Continuous ψ) (hψb : ∀ x, |ψ x| ≤ 2)
    (hdc : Continuous d) (hdb : ∀ x, |d x| ≤ 1) :
    Integrable (fun x => ψ x * d x) μ := by
  refine Integrable.mono' (integrable_const (2 : ℝ)) (hψc.mul hdc).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun x => ?_)
  show ‖ψ x * d x‖ ≤ 2
  rw [Real.norm_eq_abs, abs_mul]
  calc |ψ x| * |d x| ≤ 2 * 1 := mul_le_mul (hψb x) (hdb x) (abs_nonneg _) (by norm_num)
    _ = 2 := by norm_num

public theorem stabilityProbeProducts : Parisi.stabilityProbeProductsStatement := by
  unfold Parisi.stabilityProbeProductsStatement
  intro p ψ d hψ hd
  obtain ⟨-, -, hψc, hψb⟩ := hψ
  obtain ⟨-, hdb, hdL⟩ := hd
  exact integrable_mul_of_bounded hψc hψb hdL.continuous hdb

end Parisi.Stability.Proofs
