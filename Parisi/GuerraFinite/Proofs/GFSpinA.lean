module
public import Parisi.GuerraFinite.Statements.Sections

namespace Parisi.GuerraFinite.Proofs

open Parisi Cascade Local

private theorem partition_const_add {V : Type} [Fintype V] [DecidableEq V]
    (c : ℝ) (F : Spin V → ℝ) :
    partition (fun σ => c + F σ) = Real.exp c * partition F := by
  unfold partition
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Real.exp_add]

private theorem partition_pos {V : Type} [Fintype V] [DecidableEq V] (F : Spin V → ℝ) :
    0 < partition F := by
  unfold partition
  exact Finset.sum_pos (fun σ _ => Real.exp_pos (F σ))
    ⟨fun _ => true, Finset.mem_univ _⟩

private theorem tree_eq_pay {V : Type} [Fintype V] {r : ℕ}
    (p : Parameters) (q : Fin (r+1) → UnitQ) (a : V → ℝ) (z : GFMarks V r)
    (α : Branches r) (σ : Spin V) :
    gfTree (gfY p q) (fun _ _ => 1) (a, z) (α, σ) =
      gfPay (gfGap (gfY p q)) id (gfShift (gfY p q 0) 0 a) (pathMarks α z) := by
  unfold gfTree gfPay gfShift
  simp [gfWalk]

private theorem gfHA_eq_bond_add {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    (p : Parameters) (q : Fin (r+1) → UnitQ) (a : GFBonds V × (V → ℝ))
    (z : GFMarks V r) (α : Branches r) (σ : Spin V) :
    gfHA p q (a, z) (α, σ) =
      lin (gfBondRow p σ) a.1 +
        gfPay (gfGap (gfY p q)) id (gfShift (gfY p q 0) 0 a.2) (pathMarks α z) := by
  show lin (gfBondRow p σ) a.1 + gfTree (gfY p q) (fun _ _ => 1) (a.2, z) (α, σ) = _
  rw [tree_eq_pay]

public theorem GFSpinA : Parisi.GFSpinAStatement := by
  intro V _ _ r p q h a z α
  have hfun : (fun σ => gfHA p q (a, z) (α, σ) + gfField h σ) =
      fun σ => gfPay (gfGap (gfY p q)) id (gfShift (gfY p q 0) 0 a.2) (pathMarks α z) +
        (lin (gfBondRow p σ) a.1 + gfField h σ) := by
    funext σ
    rw [gfHA_eq_bond_add]
    ring
  have hsk : gfSk p h a.1 =
      Real.log (partition (fun σ => lin (gfBondRow p σ) a.1 + gfField h σ)) := rfl
  show partition (fun σ => gfHA p q (a, z) (α, σ) + gfField h σ) = _
  rw [hfun, partition_const_add, hsk, Real.exp_add, Real.exp_log (partition_pos _)]
  ring

end Parisi.GuerraFinite.Proofs
