module
public import Parisi.PeriodicApproximation.Statements.Pairs

namespace Parisi.PeriodicApproximation.Proofs

public theorem PaNear : Parisi.PaNearStatement := by
  intro hg d r x y hn
  obtain ⟨hlow, hup⟩ := hn
  have hz : latticeDist x y ≠ 0 := Nat.one_le_iff_ne_zero.mp hlow
  have hne : x ≠ y := fun h => hz (((hg d).1.1 x y).mpr h)
  filter_upwards [(hg d).2.1 {x, y}] with L hL
  have hx : x ∈ (({x, y} : Finset (Lattice d)) : Set (Lattice d)) := by simp
  have hy : y ∈ (({x, y} : Finset (Lattice d)) : Set (Lattice d)) := by simp
  have hne' : reduceSide L x ≠ reduceSide L y := fun h => hne (hL hx hy h)
  have hT : torusDist (reduceSide L x) (reduceSide L y) ≠ 0 :=
    fun h => hne' ((((hg d).2.2 L).1.1 _ _).mp h)
  have hb : (torusDist (reduceSide L x) (reduceSide L y) : ℝ) ≤ (latticeDist x y : ℝ) :=
    Nat.cast_le.mpr (((hg d).2.2 L).2.2.1 x y)
  unfold Parisi.Main.Near
  exact ⟨Nat.one_le_iff_ne_zero.mpr hT, hb.trans hup⟩

end Parisi.PeriodicApproximation.Proofs
