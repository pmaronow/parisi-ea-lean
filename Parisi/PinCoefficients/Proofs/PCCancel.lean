module
public import Parisi.PinCoefficients.Statements.Conclusion

namespace Parisi.PinCoefficients.Proofs

private lemma tau_eq_exp_neg (d : Parisi.Dim) :
    Parisi.PC.tau d = Real.exp (-(Real.log d.val)^2) := rfl

private lemma cancel_common_factor (T X C : ℝ) (q : ℕ) (hT : 0 < T)
    (h : T ^ q * X ≤ T ^ q * C) : X ≤ C :=
  le_of_mul_le_mul_left h (pow_pos hT q)

private lemma reassoc_bound (T M A : ℝ) (q : ℕ) :
    2 ^ q * (M * T ^ (q+1) * A) = T ^ q * (M * T * (2 ^ q * A)) := by
  ring

private lemma tau_mul_exp (d : Parisi.Dim) (F : ℝ) :
    Parisi.PC.tau d * Real.exp F = Real.exp (F - (Real.log d.val)^2) := by
  rw [tau_eq_exp_neg, ← Real.exp_add, sub_eq_add_neg]
  congr 1
  ring

public theorem PCCancel : Parisi.PCCancelStatement := by
  intro p d b q M x hM hA hx
  have hT : 0 < Parisi.PC.tau d := by
    rw [tau_eq_exp_neg]
    exact Real.exp_pos _

  have h1 : |x| ≤ M * Parisi.PC.tau d *
      (2 ^ q * (1 + 2 * Parisi.PC.penalty p b q)) := by
    have hx2 := hx
    rw [reassoc_bound] at hx2
    exact cancel_common_factor _ _ _ q hT hx2

  have h2 : M * Parisi.PC.tau d * (2 ^ q * (1 + 2 * Parisi.PC.penalty p b q)) ≤
      M * Parisi.PC.tau d * Real.exp (Parisi.PC.finalRate p * (b:ℝ)^3) :=
    mul_le_mul_of_nonneg_left hA (mul_nonneg hM hT.le)

  have h3 : M * Parisi.PC.tau d * Real.exp (Parisi.PC.finalRate p * (b:ℝ)^3) =
      M * Real.exp (Parisi.PC.finalRate p * (b:ℝ)^3 - (Real.log d.val)^2) := by
    rw [mul_assoc, tau_mul_exp]
  calc |x| ≤ M * Parisi.PC.tau d * (2 ^ q * (1 + 2 * Parisi.PC.penalty p b q)) := h1
    _ ≤ M * Parisi.PC.tau d * Real.exp (Parisi.PC.finalRate p * (b:ℝ)^3) := h2
    _ = M * Real.exp (Parisi.PC.finalRate p * (b:ℝ)^3 - (Real.log d.val)^2) := h3

end Parisi.PinCoefficients.Proofs
