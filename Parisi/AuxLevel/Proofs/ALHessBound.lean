module
public import Parisi.AuxLevel.Statements.Regularity

namespace Parisi.AuxLevel.Proofs

open scoped ContDiff
open Parisi Parisi.Spatial

public theorem ALHessBound : Parisi.ALHessBoundStatement := by
  intro p d L hp hbound k hk z i j

  have hsm : ∀ n ≤ depth d,
      ContDiff ℝ ∞ (backward (profileEnergy p (torusK d L) (noisePart z)) 1 n) := by
    intro n hn
    have h : ContDiff ℝ ∞ (levelFun p z 1 (depth d - n)) := (hp.2.1 (depth d - n) (Nat.sub_le _ _) z).1
    have e : depth d - (depth d - n) = n := Nat.sub_sub_self hn
    have e2 : levelFun p z 1 (depth d - n)
        = backward (profileEnergy p (torusK d L) (noisePart z)) 1 n := by
      unfold levelFun
      rw [e]
    rw [← e2]
    exact h
  have hb := hbound (profileEnergy p (torusK d L) (noisePart z)) hsm (depth d - k) (Nat.sub_le _ _)
  have key := hb.2 i j (pathAt (pathPart z) k)
  have hcast : ((depth d - k : ℕ) : ℝ) ≤ ((depth d : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le _ _)
  have hl : ((levels d : ℕ) : ℝ) = ((depth d : ℕ) : ℝ) + 1 := by
    unfold levels
    push_cast
    ring
  have hle : ((depth d - k : ℕ) : ℝ) + 1 ≤ ((levels d : ℕ) : ℝ) := by
    rw [hl]
    linarith
  have hH : |levelHessian p z k i j| ≤ 2 * (((depth d - k : ℕ) : ℝ) + 1) := key
  linarith

end Parisi.AuxLevel.Proofs
