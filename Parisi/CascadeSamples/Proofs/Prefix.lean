module
public import Parisi.CascadeSamples.Statements.Array

namespace Parisi.CascadeSamples.Proofs

open Parisi.Cascade OAI.IsingPerceptron

private lemma label_succ_apply (r : ℕ) (γ : Branches (r+1)) :
    Parisi.CascadeSamples.label (r+1) γ =
      (Nat.unpair (γ 0), Parisi.CascadeSamples.label r (Fin.tail γ)) := rfl

private lemma label_succ_cons (r : ℕ) (a : ℕ × ℕ) (β : Branches r) :
    Parisi.CascadeSamples.label (r+1) (Fin.cons (α := fun _ => ℕ) (Nat.pair a.1 a.2) β) =
      (a, Parisi.CascadeSamples.label r β) := by
  rw [label_succ_apply, Fin.cons_zero, Fin.tail_cons, Nat.unpair_pair]

private lemma cons_eq_iff' (x y : ℕ) {n : ℕ} (p q : Fin n → ℕ) :
    (Fin.cons (α := fun _ => ℕ) x p : Fin (n+1) → ℕ) = Fin.cons (α := fun _ => ℕ) y q ↔
      x = y ∧ p = q :=
  ⟨fun h => Fin.cons_injective2 h, fun h => by rw [h.1, h.2]⟩

private lemma pair_iff (a b : ℕ × ℕ) : Nat.pair a.1 a.2 = Nat.pair b.1 b.2 ↔ a = b := by
  rw [Nat.pair_eq_pair, Prod.ext_iff]

private lemma child_cons_succ (r : ℕ) (x : ℕ) (β : Branches r) (j : Fin r) :
    child (Fin.cons (α := fun _ => ℕ) x β : Branches (r+1)) j.succ =
      Fin.cons (α := fun _ => ℕ) x (child β j) := by
  funext k
  induction k using Fin.cases with
  | zero => rfl
  | succ m => rfl

private lemma child_zero_iff (r : ℕ) (α β : Branches (r+1)) :
    child α 0 = child β 0 ↔ α 0 = β 0 := by
  constructor
  · intro h
    exact congrFun h 0
  · intro h
    funext k
    obtain ⟨m, hm⟩ := k
    have hm0 : m = 0 := by
      simp at hm
      omega
    subst hm0
    exact h

private lemma prefix_aux (r : ℕ) : ∀ (v w : LabeledLeaf r) (i : Fin r),
    child ((Parisi.CascadeSamples.label r).symm v) i =
        child ((Parisi.CascadeSamples.label r).symm w) i ↔
      i.val + 1 ≤ labeledCommonDepth r v w := by
  induction r with
  | zero =>
    intro v w i
    exact Fin.elim0 i
  | succ r ih =>
    rintro ⟨a, v'⟩ ⟨b, w'⟩ i
    have hα : (Parisi.CascadeSamples.label (r+1)).symm (a, v') =
        Fin.cons (α := fun _ => ℕ) (Nat.pair a.1 a.2)
          ((Parisi.CascadeSamples.label r).symm v') := by
      rw [Equiv.symm_apply_eq, label_succ_cons, Equiv.apply_symm_apply]
    have hβ : (Parisi.CascadeSamples.label (r+1)).symm (b, w') =
        Fin.cons (α := fun _ => ℕ) (Nat.pair b.1 b.2)
          ((Parisi.CascadeSamples.label r).symm w') := by
      rw [Equiv.symm_apply_eq, label_succ_cons, Equiv.apply_symm_apply]
    rw [hα, hβ]
    induction i using Fin.cases with
    | zero =>
      rw [child_zero_iff, Fin.cons_zero, Fin.cons_zero, pair_iff]
      by_cases hab : a = b
      · subst hab
        simp [labeledCommonDepth]
      · simp [labeledCommonDepth, hab]
    | succ j =>
      rw [child_cons_succ, child_cons_succ, cons_eq_iff', pair_iff, ih v' w' j]
      by_cases hab : a = b
      · subst hab
        simp [labeledCommonDepth]
      · simp [labeledCommonDepth, hab]

public theorem Prefix : Parisi.CascadeSamples.PrefixStatement := by
  unfold Parisi.CascadeSamples.PrefixStatement
  exact prefix_aux

end Parisi.CascadeSamples.Proofs
