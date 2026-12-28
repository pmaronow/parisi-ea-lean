module
public import Parisi.SpinKernel.Statements.Profile

namespace Parisi.SpinKernel.Proofs

private lemma log_nonneg_of_one_le {m : ℝ} (hm : 1 ≤ m) : 0 ≤ Real.log m :=
  Real.log_nonneg hm

private lemma lower_pos {m D : ℝ} (hm : 1 ≤ m) : 0 < m * Real.exp (-D) :=
  mul_pos (lt_of_lt_of_le one_pos hm) (Real.exp_pos _)

private lemma log_lower {m D : ℝ} (hm : 1 ≤ m) :
    Real.log (m * Real.exp (-D)) = Real.log m + -D := by
  rw [Real.log_mul (lt_of_lt_of_le one_pos hm).ne' (Real.exp_pos _).ne', Real.log_exp]

private lemma log_upper {m D : ℝ} (hm : 1 ≤ m) :
    Real.log (m * Real.exp D) = Real.log m + D := by
  rw [Real.log_mul (lt_of_lt_of_le one_pos hm).ne' (Real.exp_pos _).ne', Real.log_exp]

public theorem spinKernelLogInterval : Parisi.spinKernelLogIntervalStatement := by
  intro m z D hm hlo hhi
  have hm0 : 0 < m := lt_of_lt_of_le one_pos hm
  have hlo0 : 0 < m * Real.exp (-D) := lower_pos hm
  have hz : 0 < z := lt_of_lt_of_le hlo0 hlo
  have hup : Real.log z ≤ Real.log m + D := by
    have h := Real.log_le_log hz hhi
    rw [log_upper hm] at h
    exact h
  have hdown : Real.log m + -D ≤ Real.log z := by
    have h := Real.log_le_log hlo0 hlo
    rw [log_lower hm] at h
    exact h
  have hnn : 0 ≤ Real.log m := log_nonneg_of_one_le hm
  rw [abs_le]
  constructor
  · linarith
  · exact hup

end Parisi.SpinKernel.Proofs
