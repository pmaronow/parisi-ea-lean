module
public import Parisi.TorusSpectrum.Statements.Rank

namespace Parisi.TorusSpectrum.Proofs

open Parisi

private theorem tilt_one_le (n u y : ℝ) (hn : 0 ≤ n) (hu : 0 ≤ u) (hy : u < y) :
    1 ≤ Real.exp (-(n * u ^ 2)) * Real.exp (u * (n * y)) := by
  rw [← Real.exp_add]
  apply Real.one_le_exp
  have hyu : 0 ≤ y - u := by linarith
  have e : -(n * u ^ 2) + u * (n * y) = n * u * (y - u) := by ring
  rw [e]
  exact mul_nonneg (mul_nonneg hn hu) hyu

private theorem tilt_nonneg (n u x : ℝ) :
    0 ≤ Real.exp (-(n * u ^ 2)) * Real.exp (-u * (n * x)) :=
  (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le

public theorem TSMarkov : Parisi.TSMarkovStatement := by
  unfold Parisi.TSMarkovStatement
  intro n u x hn hu
  split_ifs with h
  · rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h
      have h1 := tilt_one_le n u x hn hu h
      have h2 := tilt_nonneg n u x
      rw [mul_add]
      linarith
    · rw [abs_of_nonpos hx] at h
      have h1 := tilt_one_le n u (-x) hn hu h
      have e : Real.exp (u * (n * -x)) = Real.exp (-u * (n * x)) := by
        congr 1
        ring
      rw [e] at h1
      have h2 : 0 ≤ Real.exp (-(n * u ^ 2)) * Real.exp (u * (n * x)) :=
        (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
      rw [mul_add]
      linarith
  · positivity

end Parisi.TorusSpectrum.Proofs
