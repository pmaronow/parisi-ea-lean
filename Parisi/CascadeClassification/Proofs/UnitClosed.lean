module
public import Parisi.CascadeClassification.Statements.Graph

namespace Parisi.CascadeClassification.Proofs

open Parisi Parisi.CascadeClassification

private theorem continuous_entry (i j : ℕ) :
    Continuous (fun R : Arr => R i j) :=
  (continuous_apply j).comp (continuous_apply i)

private theorem continuous_entry_val (i j : ℕ) :
    Continuous (fun R : Arr => (R i j).val) :=
  continuous_subtype_val.comp (continuous_entry i j)

private theorem isClosed_symm :
    IsClosed {R : Arr | ∀ i j, R i j = R j i} := by
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun i => ?_
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun j => ?_
  exact isClosed_eq (continuous_entry i j) (continuous_entry j i)

private theorem isClosed_forms :
    IsClosed {R : Arr | ∀ n (a : Fin n → ℝ),
      0 ≤ ∑ i, ∑ j, a i * a j * (R i.val j.val).val} := by
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun n => ?_
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun a => ?_
  refine isClosed_le continuous_const ?_
  refine continuous_finsetSum _ fun i _ => ?_
  refine continuous_finsetSum _ fun j _ => ?_
  exact continuous_const.mul (continuous_entry_val i.val j.val)

private theorem isClosed_diag :
    IsClosed {R : Arr | ∀ i, (R i i).val = 1} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i =>
    isClosed_eq (continuous_entry_val i i) continuous_const

public theorem UnitClosed : Parisi.CascadeClassification.UnitClosedStatement := by
  have hset : unitArrays =
      ({R : Arr | ∀ i j, R i j = R j i} ∩
        {R : Arr | ∀ n (a : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, a i * a j * (R i.val j.val).val}) ∩
        {R : Arr | ∀ i, (R i i).val = 1} := by
    ext R
    simp only [unitArrays, Gram, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  unfold Parisi.CascadeClassification.UnitClosedStatement
  rw [hset]
  exact ((isClosed_symm.inter isClosed_forms).inter isClosed_diag)

end Parisi.CascadeClassification.Proofs
