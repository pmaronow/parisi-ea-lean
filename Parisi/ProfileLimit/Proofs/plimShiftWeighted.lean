module
public import Parisi.ProfileLimit.Statements.Translation

namespace Parisi.ProfileLimit.Proofs

private theorem torusDist_addLeft_eq {d : Dim} {L : Side}
    (hinv : ∀ x y z : Torus d L, torusDist (x+z) (y+z) = torusDist x y)
    (a x y : Torus d L) : torusDist (a+x) (a+y) = torusDist x y := by
  rw [add_comm a x, add_comm a y]
  exact hinv x y a

private theorem torusK_addLeft_eq {d : Dim} {L : Side}
    (hinv : ∀ x y z : Torus d L, torusDist (x+z) (y+z) = torusDist x y)
    (a x y : Torus d L) : torusK d L (a+x) (a+y) = torusK d L x y := by
  unfold torusK
  rw [torusDist_addLeft_eq hinv]

public theorem plimShiftWeighted : Parisi.plimShiftWeightedStatement := by
  unfold Parisi.plimShiftWeightedStatement
  intro d L hinv a x σ i j
  unfold weighted
  refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun y => ?_
  simp only [Equiv.coe_addLeft]
  rw [torusK_addLeft_eq hinv]
  rfl

end Parisi.ProfileLimit.Proofs
