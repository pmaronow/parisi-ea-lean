module
public import Parisi.LocalChain.Statements.Algebra

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial

private theorem lck_shift_sum {d : Dim} {L : Side} (s x : Torus d L) (v : Vec d L)
    (hK : ∀ x y z, torusK d L (x + z) (y + z) = torusK d L x y) :
    ∑ y, torusK d L (x + s) y * v y = ∑ y, torusK d L x y * v (y + s) := by
  calc ∑ y, torusK d L (x + s) y * v y
      = ∑ y, torusK d L (x + s) (y + s) * v (y + s) :=
        (Equiv.sum_comp (Equiv.addRight s) (fun y => torusK d L (x + s) y * v y)).symm
    _ = ∑ y, torusK d L x y * v (y + s) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hK x y s]

private theorem lck_diff_act_apply {d : Dim} {L : Side} (s : Torus d L) (v : Vec d L)
    (hK : ∀ x y z, torusK d L (x + z) (y + z) = torusK d L x y) (x : Torus d L) :
    diff s (act (torusK d L) v) x = act (torusK d L) (diff s v) x := by
  show (∑ y, torusK d L x y * v y) - (∑ y, torusK d L (x + s) y * v y) =
    ∑ y, torusK d L x y * (v y - v (y + s))
  rw [lck_shift_sum s x v hK, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => (mul_sub _ _ _).symm

public theorem LCKDiffStep : Parisi.LCKDiffStepStatement := by
  intro hKernel d L s v
  have hK : ∀ x y z, torusK d L (x + z) (y + z) = torusK d L x y :=
    (hKernel (d := d) (L := L)).2.1
  funext x
  exact lck_diff_act_apply s v hK x

end Parisi.LocalChain.Proofs

public theorem Parisi.LCKDiffStep : Parisi.LCKDiffStepStatement :=
  Parisi.LocalChain.Proofs.LCKDiffStep
