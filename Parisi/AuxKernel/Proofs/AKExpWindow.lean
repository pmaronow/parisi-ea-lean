module
public import Parisi.AuxKernel.Statements.Cuts

namespace Parisi.AuxKernel.Proofs

private theorem akExpWindow_bounds (s t u : ℝ) (h : |s - t| ≤ 1) :
    Real.exp (s * u) ≤ Real.exp ((t + 2) * u) + Real.exp ((t - 2) * u) ∧
      Real.exp (s * u) * |u| ≤ Real.exp ((t + 2) * u) + Real.exp ((t - 2) * u) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hP : 0 < Real.exp ((t + 2) * u) := Real.exp_pos _
  have hQ : 0 < Real.exp ((t - 2) * u) := Real.exp_pos _
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    have hs : s * u ≤ (t + 2) * u := by nlinarith
    have e1 : Real.exp (s * u) ≤ Real.exp ((t + 2) * u) := Real.exp_le_exp.2 hs
    have e2 : Real.exp (s * u) * u ≤ Real.exp ((t + 2) * u) := by
      calc Real.exp (s * u) * u ≤ Real.exp (s * u) * Real.exp u :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp u]) (Real.exp_pos _).le
        _ = Real.exp (s * u + u) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((t + 2) * u) := Real.exp_le_exp.2 (by nlinarith)
    exact ⟨by linarith, by linarith⟩
  · rw [abs_of_nonpos hu]
    have hs : s * u ≤ (t - 1) * u := by nlinarith
    have hs2 : s * u ≤ (t - 2) * u := by nlinarith
    have e1 : Real.exp (s * u) ≤ Real.exp ((t - 2) * u) := Real.exp_le_exp.2 hs2
    have e2 : Real.exp (s * u) * -u ≤ Real.exp ((t - 2) * u) := by
      calc Real.exp (s * u) * -u ≤ Real.exp (s * u) * Real.exp (-u) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-u)]) (Real.exp_pos _).le
        _ = Real.exp (s * u + -u) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((t - 2) * u) := Real.exp_le_exp.2 (by nlinarith)
    exact ⟨by linarith, by linarith⟩

public theorem AKExpWindow : Parisi.AKExpWindowStatement := by
  intro s t u y C hst hy
  dsimp only
  obtain ⟨h1, h2⟩ := akExpWindow_bounds s t u hst
  have hS : 0 ≤ Real.exp ((t + 2) * u) + Real.exp ((t - 2) * u) := by positivity
  constructor
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul h1 hy (abs_nonneg _) hS
  · rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul h2 hy (abs_nonneg _) hS

end Parisi.AuxKernel.Proofs
