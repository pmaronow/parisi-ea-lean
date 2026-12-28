module
public import Parisi.Branch.Statements.Shift

namespace Parisi.Branch.Proofs

private theorem exp_shift_eq_arg (ε h : ℝ) (hε : 0 < ε) :
    Real.exp (-2 * (h + Parisi.Branch.shift ε)) = Parisi.Branch.arg ε h := by
  have hexp : -2 * (h + Parisi.Branch.shift ε) = Real.log ε + -2 * h := by
    unfold Parisi.Branch.shift
    ring
  unfold Parisi.Branch.arg
  rw [hexp, Real.exp_add, Real.exp_log hε]

public theorem BranchArgument : Parisi.BranchArgumentStatement := by
  unfold Parisi.BranchArgumentStatement
  intro ε hε h
  exact exp_shift_eq_arg ε h hε

end Parisi.Branch.Proofs
