module
public import Parisi.CascadeMarking.Statements.Coordinates

namespace Parisi.CascadeMarking.Proofs

open Parisi.CascadeMarking Parisi.Cascade OAI.IsingPerceptron

private def headPath {n : ℕ} :
    Parisi.CascadeMarking.Slot (n+1) → ℕ × Option (Parisi.CascadeMarking.Slot n)
  | ⟨⟨0, _⟩, p⟩ => (p 0, none)
  | ⟨⟨j+1, h⟩, p⟩ => (p 0, some ⟨⟨j, Nat.lt_of_succ_lt_succ h⟩, Fin.tail p⟩)

private theorem headPath_succ {n : ℕ} (i : Fin n)
    (p : Branches (i.succ.val + 1)) :
    headPath (⟨i.succ, p⟩ : Parisi.CascadeMarking.Slot (n+1)) = (p 0, some ⟨i, Fin.tail p⟩) :=
  rfl

private theorem headPath_none (n d k : ℕ) :
    headPath (slot (n+1) (d, k, none)) = (Nat.pair d k, none) := by
  show headPath (⟨(0 : Fin (n+1)), fun _ => Nat.pair d k⟩ :
      Parisi.CascadeMarking.Slot (n+1)) = (Nat.pair d k, none)
  rfl

private theorem headPath_some (n d k : ℕ) (v : ForestVertex n) :
    headPath (slot (n+1) (d, k, some v)) = (Nat.pair d k, some (slot n v)) := by
  show headPath (⟨(slot n v).1.succ, Fin.cons (Nat.pair d k) (slot n v).2⟩ :
      Parisi.CascadeMarking.Slot (n+1)) = (Nat.pair d k, some (slot n v))
  generalize slot n v = w
  obtain ⟨i, q⟩ := w
  rw [headPath_succ]
  simp

private theorem slot_injective (r : ℕ) : Function.Injective (slot r) := by
  induction r with
  | zero => intro v; exact PEmpty.elim v
  | succ n ih =>
    rintro ⟨d, k, o⟩ ⟨d', k', o'⟩ h
    have hp := congrArg headPath h
    cases o with
    | none =>
      cases o' with
      | none =>
        rw [headPath_none, headPath_none] at hp
        obtain ⟨e1, e2⟩ := Nat.pair_eq_pair.mp (Prod.mk.inj hp).1
        subst e1
        subst e2
        rfl
      | some w =>
        rw [headPath_none, headPath_some] at hp
        simp at hp
    | some v =>
      cases o' with
      | none =>
        rw [headPath_some, headPath_none] at hp
        simp at hp
      | some w =>
        rw [headPath_some, headPath_some] at hp
        have hvw : slot n v = slot n w := Option.some.inj (Prod.mk.inj hp).2
        obtain ⟨e1, e2⟩ := Nat.pair_eq_pair.mp (Prod.mk.inj hp).1
        subst e1
        subst e2
        have hv : v = w := ih hvw
        subst hv
        rfl

private theorem slot_depth (r : ℕ) :
    ∀ v : ForestVertex r, (slot r v).1.val = forestVertexDepth r v := by
  induction r with
  | zero => intro v; exact PEmpty.elim v
  | succ n ih =>
    rintro ⟨d, k, o⟩
    cases o with
    | none => simp [slot, forestVertexDepth]
    | some v =>
      show (slot n v).1.val + 1 = forestVertexDepth n v + 1
      rw [ih v]

public theorem Slot : Parisi.CascadeMarking.SlotStatement := by
  unfold Parisi.CascadeMarking.SlotStatement
  intro r
  exact ⟨slot_injective r, slot_depth r⟩

end Parisi.CascadeMarking.Proofs
