module
public import Parisi.SingleTransfer.Statements.Rotation

namespace Parisi.SingleTransfer.Proofs

open Parisi Parisi.ST

variable {d : Dim} {L : Side}

private lemma roSwap_roSwap_fst (Z : Finset (Col d L)) (u : ℝ) (x : RoPair d L) :
    (roSwap Z u (roSwap Z u x)).1 = x.1 := by
  funext i
  by_cases hi : i ∈ Z
  · simp only [roSwap, rot, companion, hi, ↓reduceIte]
    linear_combination (x.1 i) * Real.sin_sq_add_cos_sq u
  · simp only [roSwap, rot, hi, ↓reduceIte]

public theorem StRoFlip : Parisi.StRoFlipStatement := by
  intro d L Z u P f x
  unfold roValue
  rw [roSwap_roSwap_fst Z u x]

end Parisi.SingleTransfer.Proofs
