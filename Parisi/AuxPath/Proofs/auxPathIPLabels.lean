module
public import Parisi.AuxPath.Statements.IPIndex

namespace Parisi.AuxPath.Proofs

open OAI.IsingPerceptron

private theorem jump_pair (e : Parisi.Cascade.Cloud) (a b : ℕ) :
    Parisi.Cascade.jump e (Nat.pair a b) = childLabelWeight e (a, b) := by
  simp [Parisi.Cascade.jump, childLabelWeight, Nat.unpair_pair]

private theorem parentPath_zero {n : ℕ} (α : Parisi.Cascade.Branches (n+1)) :
    Parisi.Cascade.parentPath α 0 = Fin.elim0 := by
  funext j
  exact j.elim0

private theorem parentPath_cons_succ {n : ℕ} (x : ℕ) (dv : Parisi.Cascade.Branches n) (i : Fin n) :
    Parisi.Cascade.parentPath (Fin.cons x dv : Parisi.Cascade.Branches (n+1)) i.succ =
      Fin.cons x (Parisi.Cascade.parentPath dv i) := by
  funext j
  induction j using Fin.cases with
  | zero => rfl
  | succ k => rfl

private theorem leafMass_cons {n : ℕ} (m : Fin (n+1) → ℝ) (w : Parisi.Cascade.Forest (n+1))
    (a b : ℕ) (dv : Parisi.Cascade.Branches n) :
    Parisi.Cascade.leafMass m w (Fin.cons (Nat.pair a b) dv) =
      childLabelWeight (w 0 Fin.elim0) (a, b) *
        Parisi.Cascade.leafMass (Fin.tail m)
          (fun i α => w i.succ (Fin.cons (Nat.pair a b) α)) dv := by
  simp only [Parisi.Cascade.leafMass]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, parentPath_cons_succ, parentPath_zero, jump_pair]

private theorem weight_eq (n : ℕ) :
    ∀ (m : Fin n → ℝ) (w : Parisi.Cascade.Forest n) (v : OAI.IsingPerceptron.LabeledLeaf n),
      labeledLeafWeight n (Parisi.AuxPath.IP.labelForest n w) v =
        Parisi.Cascade.leafMass m w (Parisi.AuxPath.IP.decode n v) := by
  induction n with
  | zero =>
    intro m w v
    simp [labeledLeafWeight, Parisi.Cascade.leafMass, Parisi.AuxPath.IP.decode]
  | succ n ih =>
    intro m w v
    obtain ⟨⟨a, b⟩, v'⟩ := v
    have h1 : labeledLeafWeight (n+1) (Parisi.AuxPath.IP.labelForest (n+1) w) ((a, b), v') =
        childLabelWeight (w 0 Fin.elim0) (a, b) *
          labeledLeafWeight n
            (Parisi.AuxPath.IP.labelForest n
              (fun i α => w i.succ (Fin.cons (Nat.pair a b) α))) v' := rfl
    have h2 : Parisi.AuxPath.IP.decode (n+1) ((a, b), v') =
        Fin.cons (Nat.pair a b) (Parisi.AuxPath.IP.decode n v') := rfl
    rw [h1, ih, h2, leafMass_cons]

private theorem decode_bijective (n : ℕ) :
    Function.Bijective (Parisi.AuxPath.IP.decode n) := by
  induction n with
  | zero =>
    refine ⟨fun x y _ => ?_, fun β => ⟨PUnit.unit, ?_⟩⟩
    · cases x
      cases y
      rfl
    · funext j
      exact j.elim0
  | succ n ih =>
    refine ⟨fun x y h => ?_, fun α => ?_⟩
    · obtain ⟨⟨a, b⟩, x'⟩ := x
      obtain ⟨⟨c, d⟩, y'⟩ := y
      have h0 : Nat.pair a b = Nat.pair c d := congrFun h 0
      have ht : Parisi.AuxPath.IP.decode n x' = Parisi.AuxPath.IP.decode n y' :=
        funext fun j => congrFun h j.succ
      have hab : a = c ∧ b = d := by
        simpa [Nat.unpair_pair] using congrArg Nat.unpair h0
      obtain ⟨rfl, rfl⟩ := hab
      have hx : x' = y' := ih.1 ht
      rw [hx]
    · obtain ⟨v', hv'⟩ := ih.2 (Fin.tail α)
      refine ⟨(Nat.unpair (α 0), v'), ?_⟩
      show Fin.cons (Nat.pair (Nat.unpair (α 0)).1 (Nat.unpair (α 0)).2)
        (Parisi.AuxPath.IP.decode n v') = α
      rw [Nat.pair_unpair, hv', Fin.cons_self_tail]

public theorem auxPathIPLabels : Parisi.auxPathIPLabelsStatement := by
  unfold Parisi.auxPathIPLabelsStatement
  intro n
  exact ⟨decode_bijective n, fun m w v => weight_eq n m w v⟩

end Parisi.AuxPath.Proofs
