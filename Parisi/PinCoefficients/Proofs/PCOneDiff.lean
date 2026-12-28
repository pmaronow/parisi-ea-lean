module
public import Parisi.PinCoefficients.Statements.Selector
import Mathlib.Algebra.Group.ForwardDiff

namespace Parisi.PinCoefficients.Proofs

open Finset

private lemma weight_sum_eq_fwdDiff (j m : ℕ) :
    (∑ v ∈ Finset.range (j+1), Parisi.PC.weight j v * (1+(v:ℝ))^m) =
      Nat.iterate (fwdDiff (1:ℝ)) j (fun r : ℝ => r ^ m) 1 := by
  rw [fwdDiff_iter_eq_sum_shift (1:ℝ) (fun r : ℝ => r ^ m) j 1]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one, Parisi.PC.weight]
  push_cast
  ring

private lemma fwdDiff_pow_lt_at_one {m j : ℕ} (h : m < j) :
    Nat.iterate (fwdDiff (1:ℝ)) j (fun r : ℝ => r ^ m) 1 = 0 := by
  have h' := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) (j := m) (n := j) h) 1
  exact h'

private lemma fwdDiff_pow_self_at_one (j : ℕ) :
    Nat.iterate (fwdDiff (1:ℝ)) j (fun r : ℝ => r ^ j) 1 = (j.factorial : ℝ) := by
  have h' := congrFun (fwdDiff_iter_eq_factorial (R := ℝ) (n := j)) 1
  exact h'

public theorem PCOneDiff : Parisi.PCOneDiffStatement := by
  intro j m hmj
  rw [weight_sum_eq_fwdDiff]
  rcases lt_or_eq_of_le hmj with h | h
  · simp only [ne_of_lt h, ↓reduceIte]
    exact fwdDiff_pow_lt_at_one h
  · simp only [h, ↓reduceIte]
    exact fwdDiff_pow_self_at_one j

end Parisi.PinCoefficients.Proofs
