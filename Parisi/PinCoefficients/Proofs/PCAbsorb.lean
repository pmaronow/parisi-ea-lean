module
public import Parisi.PinCoefficients.Statements.Conclusion

namespace Parisi.PinCoefficients.Proofs

private lemma three_le_exp_three : (3:ℝ) ≤ Real.exp 3 := by
  have h := Real.add_one_le_exp (3:ℝ)
  linarith

private lemma two_le_exp_one : (2:ℝ) ≤ Real.exp 1 := by
  have h := Real.add_one_le_exp (1:ℝ)
  linarith

private lemma two_pow_le_exp (q : ℕ) : (2:ℝ)^q ≤ Real.exp (q:ℝ) := by
  calc (2:ℝ)^q ≤ (Real.exp 1)^q := by
        gcongr
        exact two_le_exp_one
    _ = Real.exp (q:ℝ) := by
        rw [← Real.exp_nat_mul, mul_one]

private lemma rate_nonneg (p : Parisi.Parameters) : 0 ≤ Parisi.PC.rate p := by
  have ht := p.ht
  have hγ := p.hγ
  unfold Parisi.PC.rate
  linarith

private lemma cube_bound (b : ℝ) (hb1 : 1 ≤ b) : b + 3 ≤ 4 * b^3 := by
  have hsq : (0:ℝ) ≤ b^2 - 1 := by nlinarith
  have hcube : b ≤ b^3 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ b) hsq]
  linarith

private lemma absorb_zero (p : Parisi.Parameters) (q : ℕ) (hqb : q ≤ 0) :
    (2:ℝ)^q * (1 + 2 * Parisi.PC.penalty p 0 q) ≤
      Real.exp (Parisi.PC.finalRate p * ((0:ℕ):ℝ)^3) := by
  have hq0 : q = 0 := by omega
  subst hq0
  simp [Parisi.PC.penalty]

private lemma absorb_pos (p : Parisi.Parameters) (b q : ℕ) (hqb : q ≤ b) (hb : 1 ≤ b)
    (hpen : Parisi.PC.penalty p b q ≤ Real.exp (Parisi.PC.rate p * (b:ℝ)^3)) :
    (2:ℝ)^q * (1 + 2 * Parisi.PC.penalty p b q) ≤
      Real.exp (Parisi.PC.finalRate p * (b:ℝ)^3) := by
  have hb1 : (1:ℝ) ≤ (b:ℝ) := by exact_mod_cast hb
  have hqR : (q:ℝ) ≤ (b:ℝ) := by exact_mod_cast hqb
  have hcube : (0:ℝ) ≤ (b:ℝ)^3 := by positivity

  have hE1 : 1 ≤ Real.exp (Parisi.PC.rate p * (b:ℝ)^3) := by
    have h := Real.exp_le_exp.mpr (mul_nonneg (rate_nonneg p) hcube)
    rwa [Real.exp_zero] at h
  have hEnn : 0 ≤ Real.exp (Parisi.PC.rate p * (b:ℝ)^3) := Real.exp_nonneg _

  have h1 : 1 + 2 * Parisi.PC.penalty p b q ≤ 3 * Real.exp (Parisi.PC.rate p * (b:ℝ)^3) := by
    linarith

  have h2 : (2:ℝ)^q ≤ Real.exp (b:ℝ) :=
    le_trans (two_pow_le_exp q) (Real.exp_le_exp.mpr hqR)

  have h3 : 3 * Real.exp (b:ℝ) ≤ Real.exp (4 * (b:ℝ)^3) := by
    calc 3 * Real.exp (b:ℝ) ≤ Real.exp 3 * Real.exp (b:ℝ) :=
          mul_le_mul_of_nonneg_right three_le_exp_three (Real.exp_nonneg _)
      _ = Real.exp (3 + (b:ℝ)) := by rw [Real.exp_add]
      _ ≤ Real.exp (4 * (b:ℝ)^3) := Real.exp_le_exp.mpr (by linarith [cube_bound (b:ℝ) hb1])
  have hfin : Parisi.PC.finalRate p * (b:ℝ)^3 = 4 * (b:ℝ)^3 + Parisi.PC.rate p * (b:ℝ)^3 := by
    unfold Parisi.PC.finalRate
    ring
  rw [hfin, Real.exp_add]
  have h5 : (2:ℝ)^q * (1 + 2 * Parisi.PC.penalty p b q) ≤
      (2:ℝ)^q * (3 * Real.exp (Parisi.PC.rate p * (b:ℝ)^3)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h6 : (2:ℝ)^q * (3 * Real.exp (Parisi.PC.rate p * (b:ℝ)^3)) ≤
      Real.exp (b:ℝ) * (3 * Real.exp (Parisi.PC.rate p * (b:ℝ)^3)) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have h8 : (3 * Real.exp (b:ℝ)) * Real.exp (Parisi.PC.rate p * (b:ℝ)^3) ≤
      Real.exp (4 * (b:ℝ)^3) * Real.exp (Parisi.PC.rate p * (b:ℝ)^3) :=
    mul_le_mul_of_nonneg_right h3 hEnn
  calc (2:ℝ)^q * (1 + 2 * Parisi.PC.penalty p b q)
      ≤ (2:ℝ)^q * (3 * Real.exp (Parisi.PC.rate p * (b:ℝ)^3)) := h5
    _ ≤ Real.exp (b:ℝ) * (3 * Real.exp (Parisi.PC.rate p * (b:ℝ)^3)) := h6
    _ = (3 * Real.exp (b:ℝ)) * Real.exp (Parisi.PC.rate p * (b:ℝ)^3) := by ring
    _ ≤ Real.exp (4 * (b:ℝ)^3) * Real.exp (Parisi.PC.rate p * (b:ℝ)^3) := h8

public theorem PCAbsorb : Parisi.PCAbsorbStatement := by
  unfold Parisi.PCAbsorbStatement
  intro p b q hqb hpen
  rcases Nat.eq_zero_or_pos b with hb0 | hbpos
  · subst hb0
    exact absorb_zero p q hqb
  · exact absorb_pos p b q hqb (by omega) hpen

end Parisi.PinCoefficients.Proofs
