module
public import Parisi.PinProducts.Statements.Edges

namespace Parisi.PinProducts.Proofs

open Parisi Parisi.PP

private theorem sign_mul_sq (s : Bool) : (-2 * Parisi.sign s) ^ 2 = 4 := by
  cases s <;> norm_num [Parisi.sign]

private theorem exponent_boundary (v : ℝ) (s : Bool) :
    v * (-2 * Parisi.sign s) ^ 2 / 2 = 2 * v := by
  rw [sign_mul_sq]
  ring

private theorem stay_zero (p : Parameters) (d : Dim) :
    PP.response p d .stay 0 = 1 := by
  simp [PP.response, PP.intercept, PP.scaled]

private theorem stay_neg_four (p : Parameters) (d : Dim) :
    PP.response p d .stay (-4) = 0 := by
  simp only [PP.response, PP.intercept, PP.scaled]
  norm_num

private theorem split_zero (p : Parameters) (d : Dim) :
    PP.response p d .split 0 = 0 := by
  simp [PP.response, PP.intercept, PP.scaled]

private theorem split_neg_four (p : Parameters) (d : Dim) :
    PP.response p d .split (-4) = 1 := by
  simp only [PP.response, PP.intercept, PP.scaled]
  have hcoef : (0 + -Real.exp (-8 * PP.v p d) / 4 * -4 : ℝ) = Real.exp (-8 * PP.v p d) := by
    ring
  have hexp : PP.v p d * (-4 : ℝ) ^ 2 / 2 = 8 * PP.v p d := by
    ring
  rw [hcoef, hexp, ← Real.exp_add]
  have hzero : -8 * PP.v p d + 8 * PP.v p d = 0 := by ring
  rw [hzero, Real.exp_zero]

private theorem idle_zero (p : Parameters) (d : Dim) :
    PP.response p d .idle 0 = 1 := by
  simp [PP.response, PP.intercept, PP.scaled]

private theorem idle_boundary (p : Parameters) (d : Dim) (s : Bool) :
    PP.response p d .idle (-2 * Parisi.sign s) = Real.exp (2 * PP.v p d) := by
  simp only [PP.response, PP.intercept, PP.scaled]
  rw [exponent_boundary]
  ring

private theorem mark_boundary (p : Parameters) (d : Dim) (s : Bool) :
    PP.response p d .mark (-2 * Parisi.sign s) =
      Real.exp (2 * PP.v p d) * Parisi.sign s := by
  simp only [PP.response, PP.intercept, PP.scaled]
  rw [exponent_boundary]
  ring

public theorem PPEResponses : Parisi.PPEResponsesStatement := by
  intro p d
  exact ⟨stay_zero p d, stay_neg_four p d, split_zero p d, split_neg_four p d,
    idle_zero p d, fun s => ⟨idle_boundary p d s, mark_boundary p d s⟩⟩

end Parisi.PinProducts.Proofs
