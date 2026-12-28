module
public import Parisi.Branch.Statements.Density

namespace Parisi.Branch.Proofs

open Parisi Parisi.Branch Parisi.Local

private theorem pad_zero_apply {V : Type} {n : ℕ} (h : 1 ≤ n) (u : Fin n → Spin V) :
    pad u 0 = u ⟨0, h⟩ := by
  have h0 : 0 < n := by omega
  simp [pad, h0]

private theorem spinSum_split {V : Type} [Fintype V] [DecidableEq V] (i : V) (n : ℕ)
    (h : 1 ≤ n) (H : Spin V → ℝ) (E : (Fin n → Spin (Outside i)) → ℂ)
    (hbij : Function.Bijective (fun y : (Fin n → Spin (Outside i)) × (Fin n → Bool) =>
      fun j => extend i (y.1 j, y.2 j)))
    (hleft : ∀ τ b, dropSite i (extend i (τ, b)) = τ ∧ extend i (τ, b) i = b) :
    spinSum i n H E = ∑ u : Fin n → Spin (Outside i), ∑ v : Fin n → Bool,
      ((∏ j, bw H (extend i (u j, v j)) : ℝ) : ℂ) * (if v ⟨0, h⟩ then E u else 0) := by
  have hterm : ∀ (u : Fin n → Spin (Outside i)) (v : Fin n → Bool),
      ((mass (bw H) (fun j => extend i (u j, v j)) : ℝ) : ℂ) *
        (if pad (fun j => extend i (u j, v j)) 0 i then
            E (fun j => dropSite i (extend i (u j, v j))) else 0)
      = ((∏ j, bw H (extend i (u j, v j)) : ℝ) : ℂ) * (if v ⟨0, h⟩ then E u else 0) := by
    intro u v
    have hp : pad (fun j => extend i (u j, v j)) 0 i = v ⟨0, h⟩ := by
      rw [pad_zero_apply h]
      exact (hleft _ _).2
    have hE : E (fun j => dropSite i (extend i (u j, v j))) = E u :=
      congrArg E (funext fun j => (hleft _ _).1)
    rw [hp, hE, mass]
  unfold spinSum cavg
  rw [← hbij.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hterm u v

private theorem cavg_fiber_split {V : Type} [Fintype V] [DecidableEq V] (i : V) (n : ℕ)
    (h : 1 ≤ n) (H : Spin V → ℝ) (E : (Fin n → Spin (Outside i)) → ℂ)
    (hgate : ∀ v : Fin n → Bool, (∏ j, gate j.val (v j)) = if v ⟨0, h⟩ then 1 else 0) :
    cavg (fiber (fun τ b => bw H (extend i (τ, b)))) E =
      ∑ u : Fin n → Spin (Outside i), ∑ v : Fin n → Bool,
        ((∏ j, bw H (extend i (u j, v j)) : ℝ) : ℂ) * (if v ⟨0, h⟩ then E u else 0) := by
  simp only [cavg, fiber]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.prod_mul_distrib, hgate v]
  split_ifs <;> simp

public theorem BranchFiber : Parisi.BranchFiberStatement := by
  unfold Parisi.BranchFiberStatement
  intro V _ _ i n H E h hbij hleft hgate
  rw [spinSum_split i n h H E hbij hleft, cavg_fiber_split i n h H E hgate]

end Parisi.Branch.Proofs
