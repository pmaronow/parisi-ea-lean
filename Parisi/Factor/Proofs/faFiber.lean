module
public import Parisi.Factor.Statements.Field

namespace Parisi.Factor.Proofs

open Parisi

private lemma faFiber_ite_split {V : Type} [DecidableEq V] (a b i j : V) (h : a ≠ b) :
    (if s(i, j) = s(a, b) then (1 : ℝ) else 0) =
      (if i = a then (if j = b then 1 else 0) else 0) +
      (if i = b then (if j = a then 1 else 0) else 0) := by
  simp only [Sym2.eq_iff]
  by_cases hia : i = a <;> by_cases hib : i = b <;> by_cases hjb : j = b <;>
    by_cases hja : j = a <;> simp_all

private lemma faFiber_row {V : Type} [Fintype V] [DecidableEq V] (a b i : V) :
    (∑ j : V, (if i = a then (if j = b then (1 : ℝ) else 0) else 0)) =
      if i = a then 1 else 0 := by
  by_cases hi : i = a <;> simp [hi]

private lemma faFiber_pair {V : Type} [Fintype V] [DecidableEq V] (a b : V) (h : a ≠ b) :
    (∑ i : V, ∑ j : V, if s(i, j) = s(a, b) then (1 : ℝ) else 0) = 2 := by
  simp only [faFiber_ite_split a b _ _ h, Finset.sum_add_distrib, faFiber_row]
  norm_num

public theorem faFiber : Parisi.faFiberStatement := by
  intro V _ _ e
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hab : a ≠ b := by
      rintro rfl
      exact he (Sym2.mk_isDiag_iff.mpr rfl)
    exact faFiber_pair a b hab

end Parisi.Factor.Proofs
