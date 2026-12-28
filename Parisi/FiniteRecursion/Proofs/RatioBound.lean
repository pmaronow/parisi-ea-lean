module
public import Parisi.FiniteRecursion.Statements.Tail

namespace Parisi.FiniteRecursion.Proofs

private lemma ratio_factor (u A B : ℝ) (hA : 0 < A) :
    Real.exp u * A + Real.exp (-u) * B =
      Real.exp u * A * (1 + Real.exp (-2*u) * (B / A)) := by
  have hA' : A ≠ 0 := hA.ne'
  have e : Real.exp u * Real.exp (-2*u) = Real.exp (-u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have key : Real.exp u * A * (Real.exp (-2*u) * (B / A)) =
      (Real.exp u * Real.exp (-2*u)) * B := by
    field_simp
  rw [mul_add, mul_one, key, e]

private lemma log_factor (u A x : ℝ) (hA : 0 < A) (hx : 0 ≤ x) :
    Real.log (Real.exp u * A * (1 + x)) = u + Real.log A + Real.log (1 + x) := by
  have h1 : Real.exp u * A ≠ 0 := (mul_pos (Real.exp_pos u) hA).ne'
  have h2 : (1 + x) ≠ 0 := by
    have : (0:ℝ) < 1 + x := by linarith
    exact this.ne'
  rw [Real.log_mul h1 h2, Real.log_mul (Real.exp_pos u).ne' hA.ne', Real.log_exp]

private lemma div_le_of_ratio (A B C : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hAB : 1 ≤ A * B) (hBC : B ^ 2 ≤ C) : B / A ≤ C := by
  have hB2 : B ≤ A * B ^ 2 := by nlinarith
  have hAC : A * B ^ 2 ≤ A * C := mul_le_mul_of_nonneg_left hBC hA.le
  rw [div_le_iff₀ hA]
  nlinarith

public theorem RatioBound : Parisi.FiniteRecursion.RatioBoundStatement := by
  intro u A B C hA hB hAB hBC
  have hfac := ratio_factor u A B hA
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.exp (-2*u) * (B / A) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact mul_nonneg (Real.exp_pos _).le (div_nonneg hB.le hA.le)
  rw [← hx] at hfac
  have hlog : Real.log (Real.exp u * A + Real.exp (-u) * B) =
      u + Real.log A + Real.log (1 + x) := by
    rw [hfac, log_factor u A x hA hx0]
  have hnn : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  have hup : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + x by linarith)
    linarith
  have hBA : B / A ≤ C := div_le_of_ratio A B C hA hB hAB hBC
  have hx_le : x ≤ Real.exp (-2*u) * C := by
    rw [hx]
    exact mul_le_mul_of_nonneg_left hBA (Real.exp_pos _).le
  rw [Set.mem_Icc, hlog]
  constructor <;> linarith

end Parisi.FiniteRecursion.Proofs
