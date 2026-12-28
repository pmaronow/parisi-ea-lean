module
public import Parisi.NearFull.Statements.Rows

namespace Parisi.NearFull.Proofs

open Parisi Parisi.Local

private lemma sum_ite_mem_eq_sum_subtype {V : Type} [Fintype V] [DecidableEq V]
    (s : Finset V) (f : V → ℝ) :
    ∑ j, (if j ∈ s then f j else 0) = ∑ j : s, f j := by
  rw [Fintype.sum_ite_mem]
  exact (Finset.sum_coe_sort s f).symm

private lemma row_restored_of_mem {V : Type} [Fintype V] [DecidableEq V]
    (K : Profile V) (α : ℝ) (s : Finset V) (i : s) :
    row (restored K α s) i.val = row (retained K α s) i := by
  simp only [row, restored, retained, i.2, true_and]
  exact sum_ite_mem_eq_sum_subtype s (fun j => K i.val j / α)

private lemma rowSq_restored_of_mem {V : Type} [Fintype V] [DecidableEq V]
    (K : Profile V) (α : ℝ) (s : Finset V) (i : s) :
    rowSq (restored K α s) i.val = rowSq (retained K α s) i := by
  simp only [rowSq, restored, retained, i.2, true_and]
  have h : ∀ j : V, (if j ∈ s then K i.val j / α else (0 : ℝ)) ^ 2 =
      if j ∈ s then (K i.val j / α) ^ 2 else 0 := by
    intro j
    split_ifs <;> simp
  simp only [h]
  exact sum_ite_mem_eq_sum_subtype s (fun j => (K i.val j / α) ^ 2)

private lemma row_restored_of_nmem {V : Type} [Fintype V] [DecidableEq V]
    (K : Profile V) (α : ℝ) (s : Finset V) (i : V) (hi : i ∉ s) :
    row (restored K α s) i = 0 ∧ rowSq (restored K α s) i = 0 := by
  simp [row, rowSq, restored, hi]

public theorem nfRows : Parisi.nfRowsStatement := by
  unfold Parisi.nfRowsStatement
  intro V _ _ K α s
  dsimp only
  exact ⟨fun i => ⟨row_restored_of_mem K α s i, rowSq_restored_of_mem K α s i⟩,
    fun i hi => row_restored_of_nmem K α s i hi⟩

end Parisi.NearFull.Proofs
