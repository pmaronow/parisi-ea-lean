module
public import Parisi.AuxPath.Statements.IPIndex

namespace Parisi.AuxPath.Proofs

open Parisi.AuxPath.IP
open OAI.IsingPerceptron

private lemma decode_mk_succ (n : ℕ) (v : LabeledLeaf (n+1)) (k : ℕ) (hk : k < n)
    (h : k + 1 < n + 1) :
    decode (n+1) v ⟨k+1, h⟩ = decode n v.2 ⟨k, hk⟩ := by
  have hd : decode (n+1) v = Fin.cons (Nat.pair v.1.1 v.1.2) (decode n v.2) := rfl
  rw [hd, show (⟨k+1, h⟩ : Fin (n+1)) = (⟨k, hk⟩ : Fin n).succ from rfl, Fin.cons_succ]

private lemma child_zero_apply (n : ℕ) (v : LabeledLeaf (n+1)) (i : Fin (n+1)) :
    Parisi.Cascade.child (decode (n+1) v) i 0 = Nat.pair v.1.1 v.1.2 := by
  have hd : decode (n+1) v = Fin.cons (Nat.pair v.1.1 v.1.2) (decode n v.2) := rfl
  rw [hd]
  rfl

private lemma tail_child (n : ℕ) (v : LabeledLeaf (n+1)) (j : Fin n) :
    Fin.tail (Parisi.Cascade.child (decode (n+1) v) j.succ) =
      Parisi.Cascade.child (decode n v.2) j := by
  funext k
  have hk : k.val < n := by
    have h1 := k.isLt
    have h2 := j.isLt
    simp only [Fin.val_succ] at h1
    omega
  exact decode_mk_succ n v k.val hk (Nat.succ_lt_succ hk)

private theorem edge_aux (n : ℕ) : ∀ (v : LabeledLeaf n) (i : Fin n),
    vertex n i (Parisi.Cascade.child (decode n v) i) = edgeAt n v i := by
  induction n with
  | zero => intro v i; exact i.elim0
  | succ n ih =>
    intro v i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [vertex, Fin.cases_zero, child_zero_apply, Nat.unpair_pair]
      simp [edgeAt, nodeAt_zero]
    · rw [vertex, Fin.cases_succ, child_zero_apply, Nat.unpair_pair, tail_child, ih]
      simp [edgeAt, nodeAt_succ]

public theorem auxPathIPEdge : Parisi.auxPathIPEdgeStatement := by
  unfold Parisi.auxPathIPEdgeStatement
  intro n v i
  exact edge_aux n v i

end Parisi.AuxPath.Proofs
