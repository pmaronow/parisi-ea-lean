module
public import Parisi.WindowCoupling.Statements.Radius

namespace Parisi.WindowCoupling.Proofs

private theorem torusDist_self_le {d : Dim} {L : Side} (y : Torus d L) :
    torusDist y y ≤ 1 := by
  simp [torusDist]

private theorem dist_one_of_weightDiff_ne_zero {d : Dim} {L : Side}
    (A : Parisi.Window (Parisi.Torus d L)) (x y : Parisi.Torus d L)
    (hy : y ∉ A.val) (hne : Parisi.Main.weightDiff A x y ≠ 0) :
    Parisi.torusDist x y = 1 := by
  by_contra h1
  apply hne
  simp [Parisi.Main.weightDiff, Parisi.torusK, hy, h1]

public theorem WCSupportWitness : Parisi.WCSupportWitnessStatement := by
  intro d L _hD k A j l x y hx hne
  by_cases hy : y ∈ (A l).val
  · exact ⟨l, y, hy, torusDist_self_le y⟩
  · exact ⟨j, x, hx,
      le_of_eq (dist_one_of_weightDiff_ne_zero (A l) x y hy hne)⟩

end Parisi.WindowCoupling.Proofs
