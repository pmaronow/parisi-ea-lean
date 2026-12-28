module
public import Parisi.PinCoefficients.Statements.Conclusion

namespace Parisi.PinCoefficients.Proofs

private theorem cubic_core (K b q : ℝ) (hK : 0 ≤ K) (hq0 : 0 ≤ q) (hqb : q ≤ b) (hb : 1 ≤ b) :
    (q + 2) + b * (q + 2) + (b + 1) * (q + 1) + 2 * b + K * (q + 1) ^ 2 * b
      ≤ (12 + 4 * K) * b ^ 3 := by
  have hb0 : 0 ≤ b := by linarith

  have h1 : q + 2 ≤ 3 * b := by linarith
  have h4 : q + 1 ≤ 2 * b := by linarith
  have h0q : 0 ≤ q + 1 := by linarith

  have hbb : b * 1 ≤ b * b := mul_le_mul_of_nonneg_left hb hb0
  have hb2 : b ≤ b ^ 2 := by
    have e : b * b = b ^ 2 := by ring
    linarith
  have hb3 : b ^ 2 ≤ b ^ 3 := by
    have e : b ^ 2 * 1 ≤ b ^ 2 * b := mul_le_mul_of_nonneg_left hb (by positivity)
    have e2 : b ^ 3 = b ^ 2 * b := by ring
    linarith
  have hb1 : b ≤ b ^ 3 := le_trans hb2 hb3

  have t2 : b * (q + 2) ≤ 3 * b ^ 2 := by
    have e : b * (3 * b) = 3 * b ^ 2 := by ring
    have := mul_le_mul_of_nonneg_left h1 hb0
    linarith

  have t3 : (b + 1) * (q + 1) ≤ 4 * b ^ 2 := by
    have e : (b + 1) * (2 * b) = 2 * b ^ 2 + 2 * b := by ring
    have := mul_le_mul_of_nonneg_left h4 (by linarith : (0:ℝ) ≤ b + 1)
    linarith

  have t5 : K * (q + 1) ^ 2 * b ≤ 4 * K * b ^ 3 := by
    have hsq : (q + 1) ^ 2 ≤ (2 * b) ^ 2 := pow_le_pow_left₀ h0q h4 2
    have hKsq : K * (q + 1) ^ 2 ≤ K * (2 * b) ^ 2 := mul_le_mul_of_nonneg_left hsq hK
    have hmul : K * (q + 1) ^ 2 * b ≤ K * (2 * b) ^ 2 * b :=
      mul_le_mul_of_nonneg_right hKsq hb0
    have e : K * (2 * b) ^ 2 * b = 4 * K * b ^ 3 := by ring
    linarith
  have rhs : (12 + 4 * K) * b ^ 3 = 12 * b ^ 3 + 4 * K * b ^ 3 := by ring
  linarith

public theorem PCCubic : Parisi.PCCubicStatement := by
  intro p b q hq0 hqb hb1
  have hK : 0 ≤ 4 * p.t + 2 * p.γ := by
    have h1 := p.ht
    have h2 := p.hγ
    linarith
  unfold Parisi.PC.rate
  exact cubic_core (4 * p.t + 2 * p.γ) b q hK hq0 hqb hb1

end Parisi.PinCoefficients.Proofs
