module
public import Parisi.Branch.Statements.Product

namespace Parisi.Branch.Proofs

open Parisi.Branch

private theorem mass_nonneg_aux {X : Type} [Fintype X] {n : ℕ} {w : X → ℝ}
    (hw : ∀ x, 0 ≤ w x) (u : Fin n → X) : 0 ≤ mass (n := n) w u := by
  unfold mass
  exact Finset.prod_nonneg fun j _ => hw (u j)

private theorem mass_sum_aux {X : Type} [Fintype X] {n : ℕ} {w : X → ℝ}
    (hw : ∑ x, w x = 1) : ∑ u : Fin n → X, mass (n := n) w u = 1 := by
  calc ∑ u : Fin n → X, mass (n := n) w u
      = ∏ _j : Fin n, ∑ x, w x := by
        unfold mass
        exact (Fintype.prod_sum (fun _ x => w x)).symm
    _ = 1 := by rw [hw]; simp

private theorem avg_mass_prod_aux {X : Type} [Fintype X] {n : ℕ} (w : X → ℝ)
    (f : Fin n → X → ℝ) :
    avg (mass (n := n) w) (fun u => ∏ j, f j (u j)) = ∏ j, avg w (f j) := by
  have h : ∀ u : Fin n → X,
      mass (n := n) w u * (∏ j, f j (u j)) = ∏ j, (w (u j) * f j (u j)) := by
    intro u
    unfold mass
    exact Finset.prod_mul_distrib.symm
  unfold avg
  simp only [h]
  exact (Fintype.prod_sum (fun j x => w x * f j x)).symm

public theorem BranchProduct : Parisi.BranchProductStatement := by
  unfold Parisi.BranchProductStatement
  intro X _ n w hw
  unfold prob at hw
  refine ⟨?_, ?_⟩
  · unfold prob
    exact ⟨fun u => mass_nonneg_aux hw.1 u, mass_sum_aux hw.2⟩
  · intro f
    exact avg_mass_prod_aux w f

end Parisi.Branch.Proofs
