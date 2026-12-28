module
public import Parisi.FiniteRecursion.Statements.Evaluation

namespace Parisi.FiniteRecursion.Proofs

open Parisi.FiniteRecursion
open Parisi.Cascade Parisi.Contracts

private theorem combine_exp (h s L A B : ℝ) :
    Real.exp h * (Real.exp (1 * s + 1 ^ 2 * L / 2) * A) +
      Real.exp (-h) * (Real.exp (-1 * s + (-1) ^ 2 * L / 2) * B) =
    Real.exp (L / 2) * (Real.exp (h + s) * A + Real.exp (-(h + s)) * B) := by
  have e1 : Real.exp (1 * s + 1 ^ 2 * L / 2) = Real.exp s * Real.exp (L / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-1 * s + (-1) ^ 2 * L / 2) = Real.exp (-s) * Real.exp (L / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (h + s) = Real.exp h * Real.exp s := Real.exp_add h s
  have e4 : Real.exp (-(h + s)) = Real.exp (-h) * Real.exp (-s) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2, e3, e4]
  ring

public theorem LogAt : Parisi.FiniteRecursion.LogAtStatement := by
  intro hTS hMS p r q h x wz hyp
  have h1 := hyp 1 (by simp)
  have hm := hyp (-1) (by simp)
  have g1 : GoodTilt (gaps p q) 1 wz := h1.1
  have gm : GoodTilt (gaps p q) (-1) wz := hm.1
  have i1 := h1.2.1
  have im := hm.2.1
  have n1 := h1.2.2
  have nm := hm.2.2
  have P1 : 0 < mass (gaps p q) 1 wz := g1.2
  have Pm : 0 < mass (gaps p q) (-1) wz := gm.2

  have e1 : (∫ y, Real.exp (1 * y) ∂(oneDraw p q (x, wz)).toMeasure) =
      Real.exp (1 * (Real.sqrt (rootVar p q) * x) + 1 ^ 2 * lastVar p q / 2) *
        mass (gaps p q) 1 wz := n1
  have em : (∫ y, Real.exp (-1 * y) ∂(oneDraw p q (x, wz)).toMeasure) =
      Real.exp (-1 * (Real.sqrt (rootVar p q) * x) + (-1) ^ 2 * lastVar p q / 2) *
        mass (gaps p q) (-1) wz := nm

  have hsplit : coshMass (gaps p q) (shifted p q h x) wz =
      Real.exp (h + Real.sqrt (rootVar p q) * x) * mass (gaps p q) 1 wz +
        Real.exp (-(h + Real.sqrt (rootVar p q) * x)) * mass (gaps p q) (-1) wz :=
    hMS r (gaps p q) (shifted p q h x) wz g1 gm

  have hc : coshMean h (oneDraw p q (x, wz)) =
      Real.exp (lastVar p q / 2) * coshMass (gaps p q) (shifted p q h x) wz := by
    rw [hsplit, hTS (oneDraw p q (x, wz)) h i1 im, e1, em]
    exact combine_exp h (Real.sqrt (rootVar p q) * x) (lastVar p q)
      (mass (gaps p q) 1 wz) (mass (gaps p q) (-1) wz)
  have hpos : 0 < coshMass (gaps p q) (shifted p q h x) wz := by
    rw [hsplit]
    exact add_pos (mul_pos (Real.exp_pos _) P1) (mul_pos (Real.exp_pos _) Pm)
  show Real.log (coshMean h (oneDraw p q (x, wz))) =
    Real.log (coshMass (gaps p q) (shifted p q h x) wz) + lastVar p q / 2
  rw [hc, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
  ring

end Parisi.FiniteRecursion.Proofs
