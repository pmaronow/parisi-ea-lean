module
public import Parisi.PinnedPairing.Statements.Costs

namespace Parisi.PinnedPairing.Proofs

private lemma ppBracket_mix (g₀ h : ℝ) (hg : 0 ≤ g₀) :
    h * Real.sqrt g₀ ≤ h ^ 2 + g₀ := by
  have hs : Real.sqrt g₀ ^ 2 = g₀ := Real.sq_sqrt hg
  nlinarith [sq_nonneg (h - Real.sqrt g₀), sq_nonneg h]

private lemma ppBracket_expand (a T g₀ h : ℝ) (hg : 0 ≤ g₀) :
    a * (Real.sqrt g₀ + h) * (T * Real.sqrt g₀)
      = a * T * g₀ + a * T * (h * Real.sqrt g₀) := by
  have hss : Real.sqrt g₀ * Real.sqrt g₀ = g₀ := Real.mul_self_sqrt hg
  have e : a * (Real.sqrt g₀ + h) * (T * Real.sqrt g₀)
      = a * T * (Real.sqrt g₀ * Real.sqrt g₀) + a * T * (h * Real.sqrt g₀) := by ring
  rw [e, hss]

public theorem ppBracket : Parisi.ppBracketStatement := by
  intro f g₀ h a b o z l T Q hf hg hh ha0 ha1 hb0 hb1 hT hQ ho hz hl hhQ
  have hs0 : 0 ≤ Real.sqrt g₀ := Real.sqrt_nonneg g₀
  have hT0 : 0 ≤ T := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hTQ : 1 ≤ T * Q := by nlinarith

  have h1 : b * o ≤ 8 * f := by
    have e1 : b * o ≤ b * (8 * f) := mul_le_mul_of_nonneg_left ho hb0
    have e2 : b * (8 * f) ≤ 1 * (8 * f) :=
      mul_le_mul_of_nonneg_right hb1 (by linarith)
    linarith

  have hzT : z ≤ T * Real.sqrt g₀ := le_trans hz (mul_le_mul_of_nonneg_right hl hs0)
  have hpos : 0 ≤ a * (Real.sqrt g₀ + h) := mul_nonneg ha0 (by linarith)
  have h2 : a * (Real.sqrt g₀ + h) * z ≤ a * (Real.sqrt g₀ + h) * (T * Real.sqrt g₀) :=
    mul_le_mul_of_nonneg_left hzT hpos
  have hexp := ppBracket_expand a T g₀ h hg
  have haT : 0 ≤ a * T := mul_nonneg ha0 hT0
  have h3 : a * T * (h * Real.sqrt g₀) ≤ a * T * (h ^ 2 + g₀) :=
    mul_le_mul_of_nonneg_left (ppBracket_mix g₀ h hg) haT

  have h4 : a * T * h ^ 2 ≤ T * Q * f := by
    have e1 : a * (T * h ^ 2) ≤ 1 * (T * h ^ 2) :=
      mul_le_mul_of_nonneg_right ha1 (mul_nonneg hT0 (sq_nonneg h))
    have e2 : T * h ^ 2 ≤ T * (Q * f) := mul_le_mul_of_nonneg_left hhQ hT0
    nlinarith

  have hf1 : f ≤ T * Q * f := by nlinarith [mul_nonneg hf (sub_nonneg.2 hTQ)]

  have hg1 : a * T * g₀ ≤ T * Q * (a * g₀) := by
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg ha0 hT0) hg) (sub_nonneg.2 hQ)]
  nlinarith [h1, h2, hexp, h3, h4, hf1, hg1]

end Parisi.PinnedPairing.Proofs
