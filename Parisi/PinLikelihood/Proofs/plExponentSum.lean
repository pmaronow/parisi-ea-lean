module
public import Parisi.PinLikelihood.Statements.Moments

namespace Parisi.PinLikelihood.Proofs

open Parisi

private theorem plExponentSum_radius_sq_le (g v : ℝ) (hg : 0 < g) (hv : 0 ≤ v)
    (hr : plRadius g v ^ 2 = v / (g + v)) :
    plRadius g v ^ 2 ≤ v / g := by
  rw [hr]
  exact div_le_div_of_nonneg_left hv hg (le_add_of_nonneg_right hv)

public theorem plExponentSum : Parisi.plExponentSumStatement := by
  unfold Parisi.plExponentSumStatement
  intro hS hProf hNN hSc p d L B q
  have hγ : 0 < p.γ := p.hγ
  have hsum : ∑ y, plV p B y ≤ p.t * B.card := hS hProf p d L B
  have hterm : ∀ y, q ^ 2 * plRadii p B y ^ 2 ≤ q ^ 2 * (plV p B y / p.γ) := by
    intro y
    have hr := (hSc p.γ (plV p B y) hγ (hNN p d L B y)).2.2.2.2.2
    exact mul_le_mul_of_nonneg_left
      (plExponentSum_radius_sq_le p.γ (plV p B y) hγ (hNN p d L B y) hr) (sq_nonneg q)
  calc ∑ y, q ^ 2 * plRadii p B y ^ 2
      ≤ ∑ y, q ^ 2 * (plV p B y / p.γ) := Finset.sum_le_sum fun y _ => hterm y
    _ = q ^ 2 * (∑ y, plV p B y) / p.γ := by
        rw [← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc]
    _ ≤ q ^ 2 * (p.t * B.card) / p.γ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (sq_nonneg q)) hγ.le
    _ = q ^ 2 * p.t * B.card / p.γ := by ring

end Parisi.PinLikelihood.Proofs
