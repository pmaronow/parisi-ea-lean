module
public import Parisi.Typical.Statements.Geometry

namespace Parisi.Typical.Proofs

private lemma cont_entry (c : ℝ) (p q : ℕ) :
    Continuous (fun R : Parisi.Overlaps c => (R p q).val) :=
  continuous_subtype_val.comp ((continuous_apply q).comp (continuous_apply p))

private lemma closed_symm (c : ℝ) (i j : ℕ) :
    IsClosed {R : Parisi.Overlaps c | R i j = R j i} :=
  isClosed_eq (f := fun R : Parisi.Overlaps c => R i j) (g := fun R : Parisi.Overlaps c => R j i)
    ((continuous_apply j).comp (continuous_apply i))
    ((continuous_apply i).comp (continuous_apply j))

private lemma closed_quad (c : ℝ) (n : ℕ) (a : Fin n → ℝ) :
    IsClosed {R : Parisi.Overlaps c |
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j * (R i.val j.val).val} :=
  isClosed_le continuous_const
    (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => continuous_const.mul (cont_entry c i.val j.val))

public theorem TypicalGramArrays : Parisi.TypicalGramArraysStatement := by
  unfold Parisi.TypicalGramArraysStatement
  intro c
  have hset : {R : Parisi.Overlaps c | Parisi.Gram R} =
      {R : Parisi.Overlaps c | ∀ i j, R i j = R j i} ∩
        {R : Parisi.Overlaps c |
          ∀ n (a : Fin n → ℝ), 0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j * (R i.val j.val).val} := by
    ext R
    exact Iff.rfl
  have h1 : IsClosed {R : Parisi.Overlaps c | ∀ i j, R i j = R j i} := by
    have e : {R : Parisi.Overlaps c | ∀ i j, R i j = R j i} =
        ⋂ i, ⋂ j, {R : Parisi.Overlaps c | R i j = R j i} := by
      ext R
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [e]
    exact isClosed_iInter fun i => isClosed_iInter fun j => closed_symm c i j
  have h2 : IsClosed {R : Parisi.Overlaps c |
      ∀ n (a : Fin n → ℝ), 0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j * (R i.val j.val).val} := by
    have e : {R : Parisi.Overlaps c |
        ∀ n (a : Fin n → ℝ), 0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j * (R i.val j.val).val} =
        ⋂ n, ⋂ a : Fin n → ℝ,
          {R : Parisi.Overlaps c |
            0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j * (R i.val j.val).val} := by
      ext R
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [e]
    exact isClosed_iInter fun n => isClosed_iInter fun a => closed_quad c n a
  rw [hset]
  exact h1.inter h2

end Parisi.Typical.Proofs
