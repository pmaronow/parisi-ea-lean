module
public import Parisi.Sensitivity.Statements.Energy

namespace Parisi.Sensitivity.Proofs

private lemma sens_indicator_split {V : Type} [DecidableEq V] (a b i j : V) (hab : a ≠ b) :
    (if s(i, j) = s(a, b) then (1 : ℝ) else 0) =
      (if i = a ∧ j = b then (1 : ℝ) else 0) + (if i = b ∧ j = a then (1 : ℝ) else 0) := by
  by_cases h1 : i = a ∧ j = b
  · have h2 : ¬ (i = b ∧ j = a) := fun h => hab (h1.1.symm.trans h.1)
    have hl : s(i, j) = s(a, b) := by
      rw [Sym2.eq_iff]
      exact Or.inl h1
    rw [ite_eq_left_of_eq_true _ _ (eq_true hl), ite_eq_left_of_eq_true _ _ (eq_true h1),
      ite_eq_right_of_eq_false _ _ (eq_false h2)]
    norm_num
  · by_cases h3 : i = b ∧ j = a
    · have hl : s(i, j) = s(a, b) := by
        rw [Sym2.eq_iff]
        exact Or.inr h3
      rw [ite_eq_left_of_eq_true _ _ (eq_true hl), ite_eq_left_of_eq_true _ _ (eq_true h3),
        ite_eq_right_of_eq_false _ _ (eq_false h1)]
      norm_num
    · have hl : ¬ (s(i, j) = s(a, b)) := by
        rw [Sym2.eq_iff]
        rintro (h | h)
        · exact h1 h
        · exact h3 h
      rw [ite_eq_right_of_eq_false _ _ (eq_false hl), ite_eq_right_of_eq_false _ _ (eq_false h1),
        ite_eq_right_of_eq_false _ _ (eq_false h3)]
      norm_num

private lemma sens_ordered_count {V : Type} [Fintype V] [DecidableEq V] (a b : V) :
    (∑ i : V, ∑ j : V, (if i = a ∧ j = b then (1 : ℝ) else 0)) = 1 := by
  have inner : ∀ i : V, (∑ j : V, (if i = a ∧ j = b then (1 : ℝ) else 0)) =
      if i = a then 1 else 0 := by
    intro i
    by_cases hi : i = a
    · simp [hi]
    · simp [hi]
  rw [Finset.sum_congr rfl (fun i _ => inner i)]
  simp

public theorem SensMultiplicity : Parisi.SensMultiplicityStatement := by
  intro V _ _ e
  have key : ∀ x : Sym2 V, ¬ x.IsDiag →
      (∑ i : V, ∑ j : V, (if s(i, j) = x then (1 : ℝ) else 0)) = 2 := by
    intro x
    refine Sym2.ind (fun a b => ?_) x
    intro hx
    have hab : a ≠ b := by
      rwa [Sym2.mk_isDiag_iff] at hx
    have step : ∀ i j : V, (if s(i, j) = s(a, b) then (1 : ℝ) else 0) =
        (if i = a ∧ j = b then (1 : ℝ) else 0) + (if i = b ∧ j = a then (1 : ℝ) else 0) :=
      fun i j => sens_indicator_split a b i j hab
    simp only [step, Finset.sum_add_distrib]
    rw [sens_ordered_count a b, sens_ordered_count b a]
    norm_num
  exact key e.val e.property

end Parisi.Sensitivity.Proofs
