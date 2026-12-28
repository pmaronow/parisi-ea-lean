module
public import Parisi.LocalChain.Statements.High

namespace Parisi.LocalChain.Proofs

open Parisi

private theorem flip_involutive {d : Dim} {L : Side} (P : Equiv.Perm (Axis d))
    (hP : ∀ i, P (P i) = i) (b : Bool) :
    Function.Involutive (permuteAxes (L := L) P (fun _ => b)) := by
  intro x
  funext i
  cases b <;> simp [permuteAxes, hP]

private theorem flip_zero {d : Dim} {L : Side} (P : Equiv.Perm (Axis d)) (b : Bool) :
    permuteAxes (L := L) P (fun _ => b) 0 = 0 := by
  funext i
  cases b <;> simp [permuteAxes]

private theorem flip_axis {d : Dim} {L : Side} (k j : Axis d) (b : Bool) :
    permuteAxes (L := L) (Equiv.swap k j) (fun _ => b) (axis k) =
      if b then -axis j else axis j := by
  funext i
  have key : Equiv.swap k j i = k ↔ i = j := by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  cases b <;> simp [permuteAxes, axis, key]

public theorem LCHighAxis : Parisi.LCHighAxisStatement := by
  intro hG d L j b
  obtain ⟨_, _, _, _, _, hperm, _, _⟩ := (hG d).2.2 L
  have hP : ∀ i : Axis d, Equiv.swap (⟨0, d.property⟩ : Axis d) j
      (Equiv.swap (⟨0, d.property⟩ : Axis d) j i) = i :=
    fun i => Equiv.swap_apply_self _ _ i
  refine ⟨⟨permuteAxes (L := L) (Equiv.swap (⟨0, d.property⟩ : Axis d) j) (fun _ => b),
      permuteAxes (L := L) (Equiv.swap (⟨0, d.property⟩ : Axis d) j) (fun _ => b),
      flip_involutive _ hP b, flip_involutive _ hP b⟩,
    flip_zero _ b, flip_axis _ j b, ?_⟩
  intro x y
  exact hperm _ (fun _ => b) x y

end Parisi.LocalChain.Proofs
