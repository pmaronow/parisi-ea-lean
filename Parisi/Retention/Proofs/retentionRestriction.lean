module
public import Parisi.Retention.Statements.Finite

namespace Parisi.Retention.Proofs

open Parisi Parisi.Local

private theorem retained_valid {V : Type} [Fintype V] [DecidableEq V]
    (K : Profile V) (hK : ValidProfile K) (α : ℝ) (hα : 0 < α) (s : Finset V) :
    ValidProfile (retained K α s) := by
  unfold ValidProfile at hK ⊢
  obtain ⟨hsymm, hnonneg, hdiag⟩ := hK
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    show K x.val y.val / α = K y.val x.val / α
    rw [hsymm]
  · intro x y
    show 0 ≤ K x.val y.val / α
    exact div_nonneg (hnonneg _ _) hα.le
  · intro x
    show K x.val x.val / α = 0
    rw [hdiag, zero_div]

private theorem retained_row_le {V : Type} [Fintype V] [DecidableEq V]
    (K : Profile V) (hK : ValidProfile K) (α : ℝ) (hα : 0 < α) (s : Finset V)
    (i : s) :
    row (retained K α s) i ≤ row K i.val / α := by
  have hnn : ∀ j, 0 ≤ K i.val j := fun j => by
    unfold ValidProfile at hK
    exact hK.2.1 i.val j
  have hsub : ∑ j ∈ s, K i.val j ≤ ∑ j, K i.val j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun j _ _ => hnn j)
  have hrow : row (retained K α s) i = (∑ j ∈ s, K i.val j) / α := by
    unfold row retained
    rw [← Finset.sum_div]
    congr 1
    exact Finset.sum_coe_sort s (fun j => K i.val j)
  rw [hrow]
  unfold row
  exact div_le_div_of_nonneg_right hsub hα.le

public theorem retentionRestriction : Parisi.retentionRestrictionStatement := by
  intro X α hα s
  refine ⟨retained_valid X.K X.valid α hα s, ?_⟩
  intro i
  exact retained_row_le X.K X.valid α hα s i

end Parisi.Retention.Proofs
