module
public import Parisi.OddIteration.Statements.Envelope

namespace Parisi.OddIteration.Proofs

private theorem two_le_exp_one : (2:ℝ) ≤ Real.exp 1 := by
  have h := Real.add_one_le_exp (1:ℝ)
  linarith

private theorem eight_le_exp_three : (8:ℝ) ≤ Real.exp 3 := by
  have h3 : (2:ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) two_le_exp_one 3
  have he : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  calc (8:ℝ) = 2 ^ 3 := by norm_num
    _ ≤ (Real.exp 1) ^ 3 := h3

private theorem eight_pow_le_exp (t : ℕ) : (8:ℝ) ^ t ≤ Real.exp ((t:ℝ) * 3) := by
  have h : (8:ℝ) ^ t ≤ (Real.exp 3) ^ t :=
    pow_le_pow_left₀ (by norm_num) eight_le_exp_three t
  rw [← Real.exp_nat_mul] at h
  exact h

private theorem nat_le_exp_sq (m : ℕ) : (m:ℝ) ≤ Real.exp ((m:ℝ) ^ 2) := by
  have h := Real.add_one_le_exp ((m:ℝ) ^ 2)
  have h0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [sq_nonneg ((m:ℝ) - 1)]

public theorem OiVRadius : Parisi.oiVRadiusStatement := by
  intro m R t r hm ht hr
  have hm4 : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have ht' : (t:ℝ) ≤ 10 * (m:ℝ) ^ 2 := by exact_mod_cast ht
  have hr' : (r:ℝ) + (m:ℝ) ≤ (8:ℝ) ^ t * ((R:ℝ) + (m:ℝ)) := by exact_mod_cast hr
  have hsq : (0:ℝ) ≤ (m:ℝ) ^ 2 := sq_nonneg _
  have hX : (8:ℝ) ^ t ≤ Real.exp ((t:ℝ) * 3) := eight_pow_le_exp t
  have hm' : (m:ℝ) ≤ Real.exp ((m:ℝ) ^ 2) := nat_le_exp_sq m
  have h3t : Real.exp ((t:ℝ) * 3) ≤ Real.exp (31 * (m:ℝ) ^ 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hXE : (8:ℝ) ^ t ≤ Real.exp (31 * (m:ℝ) ^ 2) := le_trans hX h3t
  have hXm : (8:ℝ) ^ t * (m:ℝ) ≤ Real.exp (31 * (m:ℝ) ^ 2) := by
    have h1 : (8:ℝ) ^ t * (m:ℝ) ≤ Real.exp ((t:ℝ) * 3) * Real.exp ((m:ℝ) ^ 2) :=
      mul_le_mul hX hm' (Nat.cast_nonneg m) (Real.exp_pos _).le
    have h2 : Real.exp ((t:ℝ) * 3) * Real.exp ((m:ℝ) ^ 2)
        = Real.exp ((t:ℝ) * 3 + (m:ℝ) ^ 2) :=
      (Real.exp_add _ _).symm
    have h4 : Real.exp ((t:ℝ) * 3 + (m:ℝ) ^ 2) ≤ Real.exp (31 * (m:ℝ) ^ 2) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hXR : (8:ℝ) ^ t * (R:ℝ) ≤ Real.exp (31 * (m:ℝ) ^ 2) * (R:ℝ) :=
    mul_le_mul_of_nonneg_right hXE (Nat.cast_nonneg R)
  have hE : (0:ℝ) ≤ Real.exp (31 * (m:ℝ) ^ 2) := (Real.exp_pos _).le
  have hsplit : (8:ℝ) ^ t * ((R:ℝ) + (m:ℝ))
      = (8:ℝ) ^ t * (R:ℝ) + (8:ℝ) ^ t * (m:ℝ) := by ring
  have hEsplit : Real.exp (31 * (m:ℝ) ^ 2) * (2 + (R:ℝ))
      = 2 * Real.exp (31 * (m:ℝ) ^ 2) + Real.exp (31 * (m:ℝ) ^ 2) * (R:ℝ) := by ring
  linarith

end Parisi.OddIteration.Proofs
