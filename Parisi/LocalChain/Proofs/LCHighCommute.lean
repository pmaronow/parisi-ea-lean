module
public import Parisi.LocalChain.Statements.High

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial

private theorem lcHigh_commute_sum_shift {d : Dim} {L : Side} (P : Mat d L) (s : Torus d L)
    (x : Torus d L) (v : Vec d L) (hT : ∀ y, P (x + s) (y + s) = P x y) :
    ∑ y, P (x + s) y * v y = ∑ y, P x y * v (y + s) := by
  have hre : ∑ y, P (x + s) (y + s) * v (y + s) = ∑ y, P (x + s) y * v y :=
    Fintype.sum_equiv (Equiv.addRight s) (fun y => P (x + s) (y + s) * v (y + s))
      (fun y => P (x + s) y * v y) (fun _ => rfl)
  rw [← hre]
  exact Finset.sum_congr rfl fun y _ => by rw [hT y]

public theorem LCHighCommute : Parisi.LCHighCommuteStatement := by
  intro d L P hP s v
  funext x
  have hsum := lcHigh_commute_sum_shift P s x v (fun y => hP.2.2.2.1 x y s)
  simp only [act, diff]
  rw [hsum]
  simp only [mul_sub, Finset.sum_sub_distrib]

end Parisi.LocalChain.Proofs
