module
public import Parisi.PinSeries.Statements.Expansion

namespace Parisi.PinSeries.Proofs

private theorem pe_core (C a q : ℝ) (k : ℕ) (hC : 1 ≤ C) (ha : 0 < a) (hq : 1 ≤ q)
    (h : (1 - a) ^ k * ((((1 + (k : ℝ)) * a) / q) ^ q) ≤ 1) :
    (1 - a) ^ k ≤ ((C * q) ^ q * (1 + (k : ℝ)) ^ (-q)) * a ^ (-q) := by
  have hq0 : 0 < q := by linarith
  have hb : 0 < 1 + (k : ℝ) := by positivity
  have hba : 0 < (1 + (k : ℝ)) * a := mul_pos hb ha
  have hQ : 0 < q ^ q := Real.rpow_pos_of_pos hq0 q
  have hP : 0 < (1 + (k : ℝ)) ^ q := Real.rpow_pos_of_pos hb q
  have hA : 0 < a ^ q := Real.rpow_pos_of_pos ha q
  have hratio : (((1 + (k : ℝ)) * a) / q) ^ q
      = ((1 + (k : ℝ)) ^ q * a ^ q) / q ^ q := by
    rw [Real.div_rpow hba.le hq0.le, Real.mul_rpow hb.le ha.le]
  have h1 : (1 - a) ^ k * ((1 + (k : ℝ)) ^ q * a ^ q) ≤ q ^ q := by
    rw [hratio] at h
    have h2 : (1 - a) ^ k * ((1 + (k : ℝ)) ^ q * a ^ q) / q ^ q ≤ 1 := by
      rw [mul_div_assoc]
      exact h
    rw [div_le_iff₀ hQ, one_mul] at h2
    exact h2
  have hCq : q ^ q ≤ (C * q) ^ q :=
    Real.rpow_le_rpow hq0.le (le_mul_of_one_le_left hq0.le hC) hq0.le
  have h3 : (1 - a) ^ k * ((1 + (k : ℝ)) ^ q * a ^ q) ≤ (C * q) ^ q := h1.trans hCq
  have hpos : 0 < (1 + (k : ℝ)) ^ q * a ^ q := mul_pos hP hA
  rw [Real.rpow_neg hb.le, Real.rpow_neg ha.le]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_div, le_div_iff₀ hpos]
  exact h3

public theorem PsEPolynomial : Parisi.PsEPolynomialStatement := by
  intro C a q k hC ha hq h
  exact pe_core C a q k hC ha hq h

end Parisi.PinSeries.Proofs
