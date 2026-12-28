module
public import Parisi.NearFull.Statements.Selection

namespace Parisi.NearFull.Proofs

private theorem mean_nonneg_of_pointwise {V : Type} [Fintype V] (a : V → ℝ)
    (h : ∀ x, 0 ≤ a x) : 0 ≤ Parisi.mean a := by
  unfold Parisi.mean
  exact div_nonneg (Finset.sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

private theorem rowSq_nonneg {V : Type} [Fintype V] (K : Parisi.Profile V) (i : V) :
    0 ≤ Parisi.Local.rowSq K i :=
  Finset.sum_nonneg fun j _ => sq_nonneg (K i j)

private theorem thin_nonneg {V : Type} [Fintype V] (K : Parisi.Profile V) :
    0 ≤ Parisi.Local.thin K :=
  mean_nonneg_of_pointwise _ (rowSq_nonneg K)

private theorem defect_nonneg {V : Type} [Fintype V] (K : Parisi.Profile V) :
    0 ≤ Parisi.Local.defect K :=
  mean_nonneg_of_pointwise _ fun _ => sq_nonneg _

public theorem nfNonneg : Parisi.nfNonnegStatement := by
  unfold Parisi.nfNonnegStatement
  intro V _ K
  exact ⟨thin_nonneg K, defect_nonneg K⟩

end Parisi.NearFull.Proofs
