module
public import Parisi.CascadeMarking.Statements.Prefix

namespace Parisi.CascadeMarking.Proofs

open Parisi.CascadeMarking

private theorem sweep_spec (r : ℕ) (T : Type) (n : ℕ) :
    ∀ (k : ℕ) (s : Fin r → T) (y : Fin n → T) (j : Fin r),
      sweep n (fun i => writeMark r (k + i)) s y j =
        if h : k ≤ j.val ∧ j.val < k + n then y ⟨j.val - k, by omega⟩ else s j := by
  induction n with
  | zero =>
    intro k s y j
    have h : ¬ (k ≤ j.val ∧ j.val < k + 0) := by omega
    simp only [h, ↓reduceDIte]
    rfl
  | succ n ih =>
    intro k s y j
    have hf : (fun i => writeMark (T := T) r (k + (i + 1)))
        = (fun i => writeMark (T := T) r (k + 1 + i)) :=
      funext fun i => congrArg (writeMark (T := T) r) (by omega)
    have e : sweep (n + 1) (fun i => writeMark (T := T) r (k + i)) s y
        = sweep n (fun i => writeMark (T := T) r (k + 1 + i)) (writeMark r k (s, y 0)) (Fin.tail y) := by
      rw [← hf]
      rfl
    rw [e, ih (k + 1) (writeMark r k (s, y 0)) (Fin.tail y) j]
    unfold writeMark
    split_ifs <;> first
      | omega
      | rfl
      | exact congrArg y (Fin.ext (by simp; omega))

public theorem Sweep : Parisi.CascadeMarking.SweepStatement := by
  intro r T s y
  funext j
  have h : 0 ≤ j.val ∧ j.val < 0 + r := ⟨Nat.zero_le _, by have := j.isLt; omega⟩
  have e : (fun i : ℕ => writeMark (T := T) r (0 + i)) = writeMark (T := T) r :=
    funext fun i => congrArg (writeMark (T := T) r) (Nat.zero_add i)
  have key := sweep_spec r T r 0 s y j
  rw [e] at key
  rw [key]
  simp only [h]
  rfl

end Parisi.CascadeMarking.Proofs
