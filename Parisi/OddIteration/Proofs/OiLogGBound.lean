module
public import Parisi.OddIteration.Statements.Cost

namespace Parisi.OddIteration.Proofs

open Parisi

private theorem log_oiG_eq (C : ℝ) (m n v b : ℕ) :
    Real.log (oiG C m n v b) = (10 * (m:ℝ)^2) * Real.log (2 * oiH C m n v b) := by
  unfold oiG
  rw [Real.log_pow]
  push_cast
  rfl

private theorem oiLogG_of_logH : oiLogHStatement → oiLogGStatement := by
  intro hH
  unfold oiLogGStatement
  unfold oiLogHStatement at hH
  intro C m n v b hC hm hn hv
  have h := hH C m n v b hC hm hn hv
  rw [log_oiG_eq]
  have hnn : (0:ℝ) ≤ 10 * (m:ℝ)^2 := by positivity
  calc (10 * (m:ℝ)^2) * Real.log (2 * oiH C m n v b)
      ≤ (10 * (m:ℝ)^2) * (6*(C+110)*m*((m:ℝ)+Real.log ((n:ℝ)+v+b))) :=
        mul_le_mul_of_nonneg_left h hnn
    _ = 60*(C+110)*((m:ℝ)^4 + (m:ℝ)^3 * Real.log ((n:ℝ)+v+b)) := by ring

public theorem OiLogGBound : Parisi.oiLogGBoundStatement := by
  unfold Parisi.oiLogGBoundStatement
  exact oiLogG_of_logH

end Parisi.OddIteration.Proofs
