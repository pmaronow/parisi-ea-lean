module
public import Parisi.PinLikelihood.Statements.Scalar

namespace Parisi.PinLikelihood.Proofs

private lemma plCos_sq_eq (r : ℝ) (hr : 0 ≤ 1 + r) :
    Parisi.plCos r ^ 2 = (1 + r) / 2 := by
  unfold Parisi.plCos
  exact Real.sq_sqrt (by linarith)

private lemma plSin_sq_eq (r : ℝ) (hr : 0 ≤ 1 - r) :
    Parisi.plSin r ^ 2 = (1 - r) / 2 := by
  unfold Parisi.plSin
  exact Real.sq_sqrt (by linarith)

private lemma plProd_eq (a r : ℝ) (ha : 0 < a) (hsum : a ^ 2 + r ^ 2 = 1)
    (hc : Parisi.plCos r ^ 2 = (1 + r) / 2) (hs : Parisi.plSin r ^ 2 = (1 - r) / 2) :
    2 * Parisi.plCos r * Parisi.plSin r = a := by
  have hc0 : 0 ≤ Parisi.plCos r := Real.sqrt_nonneg _
  have hs0 : 0 ≤ Parisi.plSin r := Real.sqrt_nonneg _
  have h0 : 0 ≤ 2 * Parisi.plCos r * Parisi.plSin r :=
    mul_nonneg (mul_nonneg (by norm_num) hc0) hs0
  have hsq : (2 * Parisi.plCos r * Parisi.plSin r) ^ 2 = a ^ 2 := by
    have e1 : (2 * Parisi.plCos r * Parisi.plSin r) ^ 2
        = 4 * Parisi.plCos r ^ 2 * Parisi.plSin r ^ 2 := by ring
    have e2 : a ^ 2 = 1 - r ^ 2 := by linarith
    rw [e1, hc, hs, e2]
    ring
  calc 2 * Parisi.plCos r * Parisi.plSin r
      = Real.sqrt ((2 * Parisi.plCos r * Parisi.plSin r) ^ 2) := (Real.sqrt_sq h0).symm
    _ = Real.sqrt (a ^ 2) := by rw [hsq]
    _ = a := Real.sqrt_sq ha.le

public theorem plAxes : Parisi.plAxesStatement := by
  unfold Parisi.plAxesStatement
  intro a r ha hr0 hr1 hsum
  have hp : 0 ≤ 1 + r := by linarith
  have hm : 0 ≤ 1 - r := by linarith
  have hc := plCos_sq_eq r hp
  have hs := plSin_sq_eq r hm
  refine ⟨?_, ?_, ?_⟩
  · rw [hc, hs]
    ring
  · rw [hc, hs]
    ring
  · exact plProd_eq a r ha hsum hc hs

end Parisi.PinLikelihood.Proofs
