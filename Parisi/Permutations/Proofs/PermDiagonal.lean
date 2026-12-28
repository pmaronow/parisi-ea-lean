module
public import Parisi.Permutations.Statements.Trace

namespace Parisi.Permutations.Proofs

open Parisi Parisi.Local

private theorem permCross_diag_nonneg {V : Type} [Fintype V] (K Q : Profile V) (i : V)
    (hK : ∀ x y, 0 ≤ K x y) (hQ : ∀ x y, 0 ≤ Q x y) :
    0 ≤ permCross K Q i i := by
  unfold permCross
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hK i j) (hQ i j)

private theorem permCross_diag_le {V : Type} [Fintype V] (K Q : Profile V) (i : V)
    (hK : ∀ x y, 0 ≤ K x y) (hQ : ∀ x y, Q x y ≤ 1) :
    permCross K Q i i ≤ row K i := by
  unfold permCross row
  apply Finset.sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_left (hQ i j) (hK i j)
  rw [mul_one] at h
  exact h

public theorem PermDiagonal : Parisi.PermDiagonalStatement := by
  unfold Parisi.PermDiagonalStatement
  intro V _ K Q hK hQ i
  obtain ⟨_, hnn, _⟩ := hK
  have hQ' : ∀ x y, 0 ≤ Q x y ∧ Q x y ≤ 1 := fun x y => hQ x y
  exact ⟨permCross_diag_nonneg K Q i hnn (fun x y => (hQ' x y).1),
    permCross_diag_le K Q i hnn (fun x y => (hQ' x y).2)⟩

end Parisi.Permutations.Proofs
