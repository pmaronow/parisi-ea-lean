module
public import Parisi.Branch.Statements.Field

namespace Parisi.Branch.Proofs

open Parisi.Branch

private theorem setup_W_pos {n : ℕ} (d : Setup n) : 0 < d.W := by
  unfold Setup.W
  positivity

private theorem errFactor_nonneg (n : ℕ) : 0 ≤ errorFactor n := by
  unfold errorFactor
  positivity

private theorem quadFactor_nonneg (p : Parameters) (ε : ℝ) : 0 ≤ quadFactor p ε := by
  unfold quadFactor
  positivity

private theorem constants_nonneg {n : ℕ} (x : Site n) (hB : 0 ≤ x.d.B) :
    0 ≤ x.d.J ∧ 0 ≤ x.d.K := by
  have hW : 0 ≤ x.d.W := (setup_W_pos x.d).le
  constructor
  · unfold Setup.J
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB) (Nat.cast_nonneg n)) hW
  · unfold Setup.K
    exact mul_nonneg (mul_nonneg (mul_nonneg hB (errFactor_nonneg n)) (Real.exp_pos _).le) hW

private theorem error_identity {n : ℕ} (x : Site n) (ε : ℝ) :
    x.d.B * errorFactor n * quadFactor x.d.p ε * x.d.W = x.d.K * ε ^ 2 := by
  unfold Setup.K quadFactor
  ring

public theorem BranchConstants : Parisi.BranchConstantsStatement := by
  intro n x hb
  unfold Site.bounds at hb
  have hB : 0 ≤ x.d.B := hb.1
  obtain ⟨hJ, hK⟩ := constants_nonneg x hB
  refine ⟨hJ, hK, fun ε => ⟨?_, ?_⟩⟩
  · exact mul_nonneg (mul_nonneg hB (errFactor_nonneg n)) (quadFactor_nonneg x.d.p ε)
  · exact error_identity x ε

end Parisi.Branch.Proofs
