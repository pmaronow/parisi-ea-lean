module
public import Parisi.AuxKernel.Statements.Labels

namespace Parisi.AuxKernel.Proofs

private def akFwd (r : ℕ) :
    Parisi.AKChildIndex (r+1) → ℕ × (ℕ × Option (Parisi.AKChildIndex r))
  | ⟨⟨0, _⟩, β⟩ => ((Nat.unpair (β 0)).1, (Nat.unpair (β 0)).2, none)
  | ⟨⟨j+1, h⟩, β⟩ => ((Nat.unpair (β 0)).1, (Nat.unpair (β 0)).2,
      some ⟨⟨j, Nat.lt_of_succ_lt_succ h⟩, Fin.tail β⟩)

private def akBwd (r : ℕ) :
    ℕ × (ℕ × Option (Parisi.AKChildIndex r)) → Parisi.AKChildIndex (r+1)
  | (m, k, none) => ⟨⟨0, Nat.zero_lt_succ r⟩, fun _ => Nat.pair m k⟩
  | (m, k, some ⟨i, γ⟩) => ⟨i.succ, Fin.cons (Nat.pair m k) γ⟩

private lemma fin_one_eq (β : Fin 1 → ℕ) :
    (fun _ : Fin 1 => Nat.pair (Nat.unpair (β 0)).1 (Nat.unpair (β 0)).2) = β := by
  funext j
  have hj : j = 0 := Subsingleton.elim j 0
  rw [hj, Nat.pair_unpair]

private lemma cons_eq (n : ℕ) (β : Fin (n+1) → ℕ) :
    Fin.cons (Nat.pair (Nat.unpair (β 0)).1 (Nat.unpair (β 0)).2) (Fin.tail β) = β := by
  rw [Nat.pair_unpair]
  exact Fin.cons_self_tail β

private lemma akBwd_fwd (r : ℕ) (x : Parisi.AKChildIndex (r+1)) :
    akBwd r (akFwd r x) = x := by
  obtain ⟨⟨i, hi⟩, β⟩ := x
  cases i with
  | zero => exact congrArg (Sigma.mk (⟨0, hi⟩ : Fin (r+1))) (fin_one_eq β)
  | succ j => exact congrArg (Sigma.mk (⟨j+1, hi⟩ : Fin (r+1))) (cons_eq (j+1) β)

private lemma akFwd_bwd (r : ℕ) (y : ℕ × (ℕ × Option (Parisi.AKChildIndex r))) :
    akFwd r (akBwd r y) = y := by
  obtain ⟨m, k, o⟩ := y
  cases o with
  | none =>
    show ((Nat.unpair (Nat.pair m k)).1, (Nat.unpair (Nat.pair m k)).2, none) = (m, k, none)
    rw [Nat.unpair_pair]
  | some x =>
    obtain ⟨⟨i, hi⟩, γ⟩ := x
    have h0 : (Fin.cons (Nat.pair m k) γ : Fin (i+1+1) → ℕ) 0 = Nat.pair m k :=
      Fin.cons_zero _ _
    show ((Nat.unpair ((Fin.cons (Nat.pair m k) γ : Fin (i+1+1) → ℕ) 0)).1,
        (Nat.unpair ((Fin.cons (Nat.pair m k) γ : Fin (i+1+1) → ℕ) 0)).2,
        some (⟨⟨i, hi⟩, Fin.tail (Fin.cons (Nat.pair m k) γ : Fin (i+1+1) → ℕ)⟩ :
          Parisi.AKChildIndex r)) = (m, k, some ⟨⟨i, hi⟩, γ⟩)
    rw [h0, Nat.unpair_pair, Fin.tail_cons]

private def akEquiv (r : ℕ) :
    Parisi.AKChildIndex (r+1) ≃ ℕ × (ℕ × Option (Parisi.AKChildIndex r)) where
  toFun := akFwd r
  invFun := akBwd r
  left_inv := akBwd_fwd r
  right_inv := akFwd_bwd r

public theorem AKChildSplit : Parisi.AKChildSplitStatement := by
  unfold Parisi.AKChildSplitStatement
  intro r
  refine ⟨akEquiv r, fun α => ⟨rfl, fun i => rfl⟩⟩

end Parisi.AuxKernel.Proofs
