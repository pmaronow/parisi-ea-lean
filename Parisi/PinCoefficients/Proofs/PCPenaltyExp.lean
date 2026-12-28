module
public import Parisi.PinCoefficients.Statements.Conclusion

namespace Parisi.PinCoefficients.Proofs

open Parisi

private lemma le_exp_self' (x : ℝ) : x ≤ Real.exp x := by
  linarith [Real.add_one_le_exp x]

private lemma pow_le_exp_mul' {x c : ℝ} (hx : 0 ≤ x) (hxc : x ≤ Real.exp c) (n : ℕ) :
    x ^ n ≤ Real.exp ((n:ℝ) * c) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx hxc n

private lemma two_pow_le_exp (n : ℕ) : (2:ℝ) ^ n ≤ Real.exp (n:ℝ) := by
  have h := pow_le_exp_mul' (x := (2:ℝ)) (c := 1) (by norm_num)
    (by linarith [Real.add_one_le_exp (1:ℝ)]) n
  simpa using h

private lemma penalty_eq (p : Parisi.Parameters) (b q : ℕ) (hb : b ≠ 0) :
    Parisi.PC.penalty p b q =
      ((q:ℝ)+2) * (2:ℝ) ^ (b * (q+2)) * ((b:ℝ)+1) ^ (q+1) * (2:ℝ) ^ b * (2:ℝ) ^ b *
        (Real.exp (4 * p.t * ((q:ℝ)+1)^2 * (b:ℝ)) * Real.exp (2 * p.γ * ((q:ℝ)+1)^2 * (b:ℝ))) := by
  unfold Parisi.PC.penalty Parisi.PC.count Parisi.PC.capCost Parisi.PC.sumCost
  simp only [hb, ↓reduceIte]
  push_cast
  ring

public theorem PCPenaltyExp : Parisi.PCPenaltyExpStatement := by
  unfold Parisi.PCPenaltyExpStatement
  intro p b q _hqb hb1
  have hb0 : b ≠ 0 := by omega
  rw [penalty_eq p b q hb0]
  have hF1 : (q:ℝ)+2 ≤ Real.exp ((q:ℝ)+2) := by
    linarith [Real.add_one_le_exp ((q:ℝ)+2)]
  have hF2 : (2:ℝ) ^ (b * (q+2)) ≤ Real.exp ((b:ℝ) * ((q:ℝ)+2)) := by
    have h := two_pow_le_exp (b * (q+2))
    push_cast at h
    exact h
  have hF3 : ((b:ℝ)+1) ^ (q+1) ≤ Real.exp (((q:ℝ)+1) * ((b:ℝ)+1)) := by
    have h := pow_le_exp_mul' (x := (b:ℝ)+1) (c := (b:ℝ)+1) (by positivity)
      (le_exp_self' _) (q+1)
    push_cast at h
    exact h
  have hF4 : (2:ℝ) ^ b ≤ Real.exp (b:ℝ) := two_pow_le_exp b
  have hA : Real.exp (((q:ℝ)+2) + b*((q:ℝ)+2) + ((b:ℝ)+1)*((q:ℝ)+1) + 2*b +
      (4*p.t + 2*p.γ)*((q:ℝ)+1)^2*b) =
      Real.exp ((q:ℝ)+2) * Real.exp ((b:ℝ)*((q:ℝ)+2)) *
        Real.exp (((q:ℝ)+1)*((b:ℝ)+1)) * Real.exp (b:ℝ) * Real.exp (b:ℝ) *
        (Real.exp (4 * p.t * ((q:ℝ)+1)^2 * (b:ℝ)) * Real.exp (2 * p.γ * ((q:ℝ)+1)^2 * (b:ℝ))) := by
    simp only [← Real.exp_add]
    congr 1
    ring
  rw [hA]
  gcongr

end Parisi.PinCoefficients.Proofs
