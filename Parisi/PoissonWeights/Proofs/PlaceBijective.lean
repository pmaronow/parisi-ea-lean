module
public import Parisi.PoissonWeights.Statements.Forest

namespace Parisi.PoissonWeights.Proofs

private def decodeTail {r : ℕ} (j : ℕ) (hj : j < r) (β : Fin (j+1) → ℕ) : ChildIndex r :=
  ((Nat.unpair (β 0)).1, (Nat.unpair (β 0)).2, ⟨⟨j, hj⟩, Fin.tail β⟩)

private def placeInv {r : ℕ} : Vertex (r+1) → Option (ChildIndex r)
  | ⟨⟨0, _⟩, _⟩ => none
  | ⟨⟨j+1, hj⟩, β⟩ => some (decodeTail j (Nat.lt_of_succ_lt_succ hj) β)

private theorem placeInv_place {r : ℕ} (x : Option (ChildIndex r)) :
    placeInv (place r x) = x := by
  cases x with
  | none => rfl
  | some p =>
    obtain ⟨n, k, ⟨⟨i, hi⟩, β⟩⟩ := p
    simp [place, placeInv, decodeTail, Nat.unpair_pair]

private theorem place_placeInv {r : ℕ} (x : Vertex (r+1)) :
    place r (placeInv x) = x := by
  obtain ⟨⟨i, hi⟩, β⟩ := x
  cases i with
  | zero =>
    have hβ : β = Fin.elim0 := funext (fun t => t.elim0)
    subst hβ
    rfl
  | succ j =>
    have key : Fin.cons (Nat.pair (Nat.unpair (β 0)).1 (Nat.unpair (β 0)).2) (Fin.tail β) = β := by
      rw [Nat.pair_unpair, Fin.cons_self_tail]
    exact Sigma.ext (Fin.ext rfl) (heq_of_eq key)

public theorem PlaceBijective : Parisi.PoissonWeights.PlaceBijectiveStatement := by
  intro r
  exact Function.bijective_iff_has_inverse.mpr ⟨placeInv, placeInv_place, place_placeInv⟩

end Parisi.PoissonWeights.Proofs
