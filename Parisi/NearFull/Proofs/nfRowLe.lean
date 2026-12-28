module
public import Parisi.NearFull.Statements.Rows

namespace Parisi.NearFull.Proofs

open Parisi.Local

private lemma row_retained_eq {V : Type} [Fintype V] [DecidableEq V]
    (K : Profile V) (α : ℝ) (s : Finset V) (i : s) :
    row (retained K α s) i = (∑ j ∈ s, K i.val j) / α := by
  show (∑ j : s, K i.val j.val / α) = (∑ j ∈ s, K i.val j) / α
  rw [Finset.sum_div]
  exact Finset.sum_coe_sort s (fun j => K i.val j / α)

private lemma sum_subset_le_row {V : Type} [Fintype V] [DecidableEq V]
    (K : Profile V) (hK : ValidProfile K) (i : V) (s : Finset V) :
    ∑ j ∈ s, K i j ≤ row K i := by
  unfold ValidProfile at hK
  unfold row
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun j _ _ => hK.2.1 i j)

private lemma row_retained_le {V : Type} [Fintype V] [DecidableEq V]
    (K : Profile V) (C : Parisi.Local.Radius) (α : ℝ) (s : Finset V)
    (hK : ValidProfile K) (hC : ∀ i, row K i ≤ C.val)
    (hα : α ∈ Set.Ioo (1/2 : ℝ) 1) (i : s) :
    row (retained K α s) i ≤ 2 * C.val := by
  rw [row_retained_eq]
  rcases hα with ⟨h1, _⟩
  have hα0 : 0 < α := by linarith
  have hCnn : (0 : ℝ) ≤ 2 * C.val := by
    have := C.property
    linarith
  have hnum : ∑ j ∈ s, K i.val j ≤ C.val :=
    (sum_subset_le_row K hK i.val s).trans (hC i.val)
  have hmul : 2 * C.val * (1/2 : ℝ) ≤ 2 * C.val * α :=
    mul_le_mul_of_nonneg_left h1.le hCnn
  rw [div_le_iff₀ hα0]
  linarith

public theorem nfRowLe : Parisi.nfRowLeStatement := by
  unfold Parisi.nfRowLeStatement
  intro V _ _ K C α s hK hC hα i
  exact row_retained_le K C α s hK hC hα i

end Parisi.NearFull.Proofs
