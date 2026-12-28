module
public import Parisi.Branch.Statements.Split

namespace Parisi.Branch.Proofs

open Parisi.Local Parisi.Branch

private theorem sum_eq_sum_ne {V : Type} [Fintype V] [DecidableEq V] (i : V)
    (g : V → ℝ) (hg : g i = 0) :
    ∑ j, g j = ∑ j : {j : V // j ≠ i}, g j.1 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne g i, hg, zero_add]

private theorem sum_dite_ne {V : Type} [Fintype V] [DecidableEq V] (i : V)
    (F : (j : V) → j ≠ i → ℝ) :
    ∑ j, (if h : j ≠ i then F j h else 0) = ∑ j : {j : V // j ≠ i}, F j.1 j.2 := by
  refine (sum_eq_sum_ne i (fun j => if h : j ≠ i then F j h else 0) (by simp)).trans ?_
  exact Finset.sum_congr rfl fun j _ => by simp [j.2]

private theorem weighted_outside {V : Type} [Fintype V] [DecidableEq V]
    (K : Profile V) (i : V) (hK : K i i = 0) (σ : ℕ → Spin V) (a b : ℕ) :
    weighted (K i) σ a b =
      weighted (fun j : {j : V // j ≠ i} => K i j.1) (fun k => dropSite i (σ k)) a b := by
  unfold weighted
  exact sum_eq_sum_ne i (fun v => K i v * u σ a b v) (by simp [u, hK])

private theorem fullTest_eq {n : ℕ} (x : Site n) (σ : ℕ → Spin x.D.V) :
    x.fullTest σ = x.outsideTest (fun j => dropSite x.i (σ j)) := by
  unfold Site.fullTest Site.outsideTest readOff
  congr 1
  funext k
  exact weighted_outside x.D.K x.i (x.D.valid.2.2 x.i) σ _ _

private theorem localY_eq {n : ℕ} (x : Site n) (z : Noise x.D.V) (σ : Spin x.D.V) :
    x.localY z σ = x.Y (x.parts z).2.1 (dropSite x.i σ) := by
  show fieldAtSite x.d.p x.D.K x.i z σ =
    incident x.d.p x.D.K x.i (fun j => z (index x.i (Sum.inr (Sum.inl j)))) (dropSite x.i σ)
  unfold fieldAtSite incident
  refine (sum_dite_ne x.i _).trans ?_
  rfl

public theorem BranchAgree : Parisi.BranchAgreeStatement := by
  unfold Parisi.BranchAgreeStatement
  intro n x
  unfold Parisi.Branch.Site.agrees
  exact ⟨fun z σ => localY_eq x z σ, fun σ => fullTest_eq x σ⟩

end Parisi.Branch.Proofs
