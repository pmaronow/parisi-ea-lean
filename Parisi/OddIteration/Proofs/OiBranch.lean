module
public import Parisi.OddIteration.Statements.Cost

namespace Parisi.OddIteration.Proofs

open Parisi.Spatial

public theorem OiBranch : Parisi.oiBranchStatement := by
  unfold Parisi.oiBranchStatement
  intro d L C H E N r m n v R hout hH
  have h1 := hout.1
  have h2 := hout.2.1
  have hd : (0:ℝ) < ((d.val : ℕ) : ℝ) := Nat.cast_pos.mpr d.pos
  have h3 : ((d.val : ℕ) : ℝ) * mass (E.children.filter fun a => decide (len a.2.chain < len N.chain)) ≤
      ((d.val : ℕ) : ℝ) * (v * shortSize m v / ((d.val : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left h2 hd.le
  have h4 : ((d.val : ℕ) : ℝ) * (v * shortSize m v / ((d.val : ℕ) : ℝ)) = v * shortSize m v :=
    mul_div_cancel₀ _ hd.ne'
  unfold Parisi.oiCharged
  linarith

end Parisi.OddIteration.Proofs
