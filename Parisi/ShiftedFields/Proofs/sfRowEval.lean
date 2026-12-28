module
public import Parisi.ShiftedFields.Statements.Pair

namespace Parisi.ShiftedFields.Proofs

private theorem sum_ite_mul_single {I : Type} [Fintype I] [DecidableEq I]
    (i : I) (c : ℝ) (f : I → ℝ) :
    ∑ j : I, (if j = i then c else 0) * f j = c * f i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

public theorem sfRowEval : Parisi.sfRowEvalStatement := by
  unfold Parisi.sfRowEvalStatement
  intro I _ _ i c z
  unfold Parisi.Local.lin Parisi.sfRow
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [sum_ite_mul_single i c.1 (fun j => z (.inl j)),
    sum_ite_mul_single i c.2 (fun j => z (.inr j))]

end Parisi.ShiftedFields.Proofs
