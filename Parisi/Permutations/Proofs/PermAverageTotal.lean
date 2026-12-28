module
public import Parisi.Permutations.Statements.Average

namespace Parisi.Permutations.Proofs

open Parisi

private lemma perm_sum_fixed {V : Type} [Fintype V] [DecidableEq V] (K : Profile V)
    (π : Equiv.Perm V) :
    ∑ i, ∑ j, K (π i) (π j) = ∑ i, ∑ j, K i j := by
  calc ∑ i, ∑ j, K (π i) (π j)
      = ∑ i, ∑ j, K (π i) j :=
        Finset.sum_congr rfl fun i _ => Equiv.sum_comp π (fun j => K (π i) j)
    _ = ∑ i, Parisi.Local.row K (π i) := rfl
    _ = ∑ i, Parisi.Local.row K i := Equiv.sum_comp π (Parisi.Local.row K)
    _ = ∑ i, ∑ j, K i j := rfl

private lemma perm_total_sum {V : Type} [Fintype V] [DecidableEq V] (K : Profile V) :
    ∑ i, ∑ j, Parisi.permAverage K i j = ∑ i, ∑ j, K i j := by
  have hn : (Fintype.card (Equiv.Perm V) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm V)).ne'
  have h1 : ∀ i j, Parisi.permAverage K i j =
      (∑ π : Equiv.Perm V, K (π i) (π j)) / (Fintype.card (Equiv.Perm V) : ℝ) :=
    fun i j => rfl
  have h2 : ∑ i, ∑ j, Parisi.permAverage K i j =
      (∑ i, ∑ j, ∑ π : Equiv.Perm V, K (π i) (π j)) / (Fintype.card (Equiv.Perm V) : ℝ) := by
    simp only [h1, Finset.sum_div]
  have h3 : ∑ i, ∑ j, ∑ π : Equiv.Perm V, K (π i) (π j) =
      ∑ π : Equiv.Perm V, ∑ i, ∑ j, K i j := by
    calc ∑ i, ∑ j, ∑ π : Equiv.Perm V, K (π i) (π j)
        = ∑ i, ∑ π : Equiv.Perm V, ∑ j, K (π i) (π j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ π : Equiv.Perm V, ∑ i, ∑ j, K (π i) (π j) := Finset.sum_comm
      _ = ∑ π : Equiv.Perm V, ∑ i, ∑ j, K i j :=
          Finset.sum_congr rfl fun π _ => perm_sum_fixed K π
  rw [h2, h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hn

public theorem PermAverageTotal : Parisi.PermAverageTotalStatement := by
  intro V _ _ _ K
  show (∑ i, ∑ j, Parisi.permAverage K i j) / (Fintype.card V : ℝ) =
    (∑ i, ∑ j, K i j) / (Fintype.card V : ℝ)
  rw [perm_total_sum K]

end Parisi.Permutations.Proofs
