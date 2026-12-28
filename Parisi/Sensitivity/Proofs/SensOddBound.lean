module
public import Parisi.Sensitivity.Statements.Basic

namespace Parisi.Sensitivity.Proofs

open Parisi

private lemma sensOdd_lipschitz {ψ : ℝ → ℝ} (h : Parisi.SensOdd ψ) : LipschitzWith 2 ψ := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simpa [Real.dist_eq] using h.2 x y

private lemma sensOdd_zero {ψ : ℝ → ℝ} (h : Parisi.SensOdd ψ) : ψ 0 = 0 := by
  have h0 := h.1 0
  rw [neg_zero] at h0
  linarith

private lemma sensOdd_growth {ψ : ℝ → ℝ} (h : Parisi.SensOdd ψ) (x : ℝ) :
    |ψ x| ≤ 2 * |x| := by
  have hx := h.2 x 0
  simpa [sensOdd_zero h] using hx

public theorem SensOddBound : Parisi.SensOddBoundStatement := by
  intro ψ hψ
  exact ⟨(sensOdd_lipschitz hψ).continuous, sensOdd_zero hψ, sensOdd_growth hψ⟩

end Parisi.Sensitivity.Proofs
