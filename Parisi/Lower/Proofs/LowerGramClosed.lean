module
public import Parisi.Lower.Statements.Topology

namespace Parisi.Lower.Proofs

private theorem gram_symm_isClosed (C : ℝ) :
    IsClosed {R : Overlaps C | ∀ i j, R i j = R j i} := by
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  exact isClosed_eq (by fun_prop) (by fun_prop)

private theorem gram_psd_isClosed (C : ℝ) :
    IsClosed {R : Overlaps C |
      ∀ n (a : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, a i * a j * (R i.val j.val).val} := by
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun n => isClosed_iInter fun a => ?_
  exact isClosed_le continuous_const (by fun_prop)

public theorem LowerGramClosed : Parisi.LowerGramClosedStatement := by
  intro C
  have h : {R : Overlaps C.val | Gram R} =
      {R : Overlaps C.val | ∀ i j, R i j = R j i} ∩
        {R : Overlaps C.val |
          ∀ n (a : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, a i * a j * (R i.val j.val).val} :=
    Set.ext fun _ => Iff.rfl
  rw [h]
  exact (gram_symm_isClosed C.val).inter (gram_psd_isClosed C.val)

end Parisi.Lower.Proofs
