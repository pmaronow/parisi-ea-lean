module
public import Parisi.Branch.Statements.Shift

namespace Parisi.Branch.Proofs

open Parisi Parisi.Local

private lemma norm_phase_eq_one (ω x : ℝ) : ‖phase ω x‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

private lemma phase_sub_eq (ω u v : ℝ) :
    phase ω u - phase ω v =
      phase ω v * (Complex.exp (Complex.I * ((ω * (u - v) : ℝ) : ℂ)) - 1) := by
  have h : phase ω u = phase ω v * Complex.exp (Complex.I * ((ω * (u - v) : ℝ) : ℂ)) := by
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h]
  ring

public theorem BranchPhase : Parisi.BranchPhaseStatement := by
  unfold Parisi.BranchPhaseStatement
  intro ω u v
  rw [phase_sub_eq, norm_mul, norm_phase_eq_one, one_mul]
  calc ‖Complex.exp (Complex.I * ((ω * (u - v) : ℝ) : ℂ)) - 1‖ ≤ ‖ω * (u - v)‖ :=
        Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = |ω| * |u - v| := by rw [Real.norm_eq_abs, abs_mul]

end Parisi.Branch.Proofs
