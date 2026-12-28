module
public import Parisi.LocalChain.Statements.Norm

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial

private theorem lcDiagAct_apply {d : Dim} {L : Side} (v w : Vec d L) (x : Torus d L) :
    act (diag v) w x = v x * w x := by
  simp [act, diag, ite_mul]

private theorem lcDiagTerm_le {a w : ℝ} (ha : a ^ 2 ≤ 1) : (a * w) ^ 2 ≤ w ^ 2 := by
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg w) ha

public theorem LCNormDiagOp : Parisi.LCNormDiagOpStatement := by
  intro d L v hv
  unfold OpBound
  refine ⟨zero_le_one, fun w => ?_⟩
  have hsq : ∀ x, (v x) ^ 2 ≤ 1 := fun x => by
    rw [sq_le_one_iff_abs_le_one]
    exact hv x
  unfold sizeSq
  rw [one_pow, one_mul]
  apply Finset.sum_le_sum
  intro x _
  rw [lcDiagAct_apply]
  exact lcDiagTerm_le (hsq x)

end Parisi.LocalChain.Proofs

public theorem Parisi.LCNormDiagOp : Parisi.LCNormDiagOpStatement :=
  Parisi.LocalChain.Proofs.LCNormDiagOp
