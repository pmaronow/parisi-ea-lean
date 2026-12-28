module
public import Parisi.CavityApproximation.Statements.Continuity

namespace Parisi.CavityApproximation.Proofs

open Filter Topology Set

private lemma gram_symm_closed (C : ℝ) :
    IsClosed {R : Parisi.Overlaps C | ∀ i j, R i j = R j i} := by
  have h : {R : Parisi.Overlaps C | ∀ i j, R i j = R j i} =
      ⋂ i, ⋂ j, {R : Parisi.Overlaps C | R i j = R j i} := by
    ext R
    simp
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (by fun_prop) (by fun_prop)

private lemma gram_form_continuous {C : ℝ} (n : ℕ) (a : Fin n → ℝ) :
    Continuous fun R : Parisi.Overlaps C =>
      ∑ i, ∑ j, a i * a j * (R i.val j.val).val := by
  fun_prop

private lemma gram_nonneg_closed (C : ℝ) :
    IsClosed {R : Parisi.Overlaps C |
      ∀ n (a : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, a i * a j * (R i.val j.val).val} := by
  have h : {R : Parisi.Overlaps C |
      ∀ n (a : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, a i * a j * (R i.val j.val).val} =
      ⋂ n, ⋂ a : Fin n → ℝ,
        {R : Parisi.Overlaps C | 0 ≤ ∑ i, ∑ j, a i * a j * (R i.val j.val).val} := by
    ext R
    simp
  rw [h]
  exact isClosed_iInter fun n => isClosed_iInter fun a =>
    isClosed_le continuous_const (gram_form_continuous n a)

public theorem caGramClosed : Parisi.caGramClosedStatement := by
  intro C
  have h : {R : Parisi.Overlaps C | Parisi.Gram R} =
      {R : Parisi.Overlaps C | ∀ i j, R i j = R j i} ∩
        {R : Parisi.Overlaps C |
          ∀ n (a : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, a i * a j * (R i.val j.val).val} := by
    ext R
    exact Iff.rfl
  rw [h]
  exact (gram_symm_closed C).inter (gram_nonneg_closed C)

end Parisi.CavityApproximation.Proofs
