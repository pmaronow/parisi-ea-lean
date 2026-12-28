module
public import Parisi.CascadeMarking.Statements.Coordinates

namespace Parisi.CascadeMarking.Proofs

open Parisi.CascadeMarking Parisi.Cascade OAI.IsingPerceptron

private theorem sigma_eq_of_eq_fun {n : ℕ} (i : Fin n) {f g : Branches (i.val + 1)}
    (h : f = g) : (⟨i, f⟩ : Slot n) = ⟨i, g⟩ := by
  subst h
  rfl

private theorem edge_aux : ∀ (n : ℕ) (v : LabeledLeaf n) (i : Fin n),
    slot n (edgeAt n v i) = ⟨i, child (labels n v) i⟩
  | 0, _, i => i.elim0
  | n+1, v, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [edgeAt, nodeAt_zero]
      refine sigma_eq_of_eq_fun _ ?_
      funext t
      have ht : t = 0 := Fin.fin_one_eq_zero t
      subst ht
      rfl
    · have h := edge_aux n v.2 j
      rw [edgeAt, nodeAt_succ]
      dsimp only [slot]
      rw [h]
      refine sigma_eq_of_eq_fun _ ?_
      funext t
      refine Fin.cases ?_ (fun t' => ?_) t
      · rfl
      · rfl

public theorem Edge : Parisi.CascadeMarking.EdgeStatement := by
  intro r v i
  exact edge_aux r v i

end Parisi.CascadeMarking.Proofs
