module
public import Parisi.Branch.Statements.Site

namespace Parisi.Branch.Proofs

open Parisi Parisi.Branch Parisi.Local

private lemma norm_phase_eq_one (ω y : ℝ) : ‖phase ω y‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

private lemma abs_sub_le_two_mul {a b A : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ A) :
    |a - b| ≤ 2 * A := by
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  rw [abs_le]
  constructor <;> linarith

public theorem BranchBound : Parisi.BranchBoundStatement := by
  unfold Parisi.BranchBoundStatement
  intro n x hA hfull hout hcen
  have hB : x.d.B = 2 * x.d.A + 1 := rfl
  unfold Parisi.Branch.Site.bounds
  refine ⟨?_, ?_, ?_⟩
  · rw [hB]
    linarith
  · intro σ
    rw [hB]
    have h := abs_sub_le_two_mul (hfull σ) hcen
    linarith
  · intro g u
    rw [hB]
    unfold Parisi.Branch.Site.E
    rw [norm_mul, Complex.norm_real, norm_phase_eq_one, mul_one, Real.norm_eq_abs]
    have h := abs_sub_le_two_mul (hout (pad u)) hcen
    linarith

end Parisi.Branch.Proofs
