module
public import Parisi.Branch.Statements.Density

namespace Parisi.Branch.Proofs

open Parisi Parisi.Branch

private lemma index_sum {X : Type} {n : ℕ} {q : X → Bool → ℝ} {w M : X → ℝ} {s m : ℝ}
    (hq : single q w M s m) (u : Fin n → X) (j : Fin n) :
    ∑ b : Bool, q (u j) b * gate j.val b =
      w (u j) * (1 + s * other M u j) / (1 + s * m) := by
  rw [Fintype.sum_bool, hq (u j) true, hq (u j) false]
  unfold gate other
  by_cases h : j.val = 0
  · simp [h]
  · simp [h]
    ring

private lemma prod_index (X : Type) (n : ℕ) (w M : X → ℝ) (s m : ℝ) (u : Fin n → X) :
    ∏ j : Fin n, (w (u j) * (1 + s * other M u j) / (1 + s * m)) =
      mass w u * dens M m s u := by
  unfold mass dens
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ring

public theorem BranchFiberMass : Parisi.BranchFiberMassStatement := by
  intro X n q w M s m hq u
  have hsplit : fiber q u =
      ∏ j : Fin n, ∑ b : Bool, q (u j) b * gate j.val b := by
    unfold fiber
    exact (Fintype.prod_sum (fun j b => q (u j) b * gate j.val b)).symm
  rw [hsplit]
  rw [Finset.prod_congr rfl (fun j _ => index_sum hq u j)]
  exact prod_index X n w M s m u

end Parisi.Branch.Proofs
