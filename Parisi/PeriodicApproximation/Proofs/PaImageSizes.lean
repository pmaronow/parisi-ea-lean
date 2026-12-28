module
public import Parisi.PeriodicApproximation.Statements.Projection

namespace Parisi.PeriodicApproximation.Proofs

open Filter

private theorem mem_projectWindow_val {d : Dim} {L : Side} {A : Window (Lattice d)}
    {x : Torus d L} (hx : x ∈ (projectWindow L A).val) :
    ∃ y ∈ A.val, reduceSide L y = x := by
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
  exact ⟨y, hy, hyx⟩

private theorem torusDist_reduce_le (hG : Parisi.Contracts.GeometryStatement)
    (d : Dim) (L : Side) (x y : Lattice d) :
    torusDist (reduceSide L x) (reduceSide L y) ≤ latticeDist x y :=
  ((hG d).2.2 L).2.2.1 x y

public theorem PaImageSizes : Parisi.PaImageSizesStatement := by
  unfold Parisi.PaImageSizesStatement
  intro hG k A L hA hcard
  unfold Admissible at hA ⊢
  obtain ⟨hsize, b, hb0, hdiam⟩ := hA
  refine ⟨fun N => ?_, b, hb0, ?_⟩
  · exact (hsize N).mono fun d hd i => by
      show N ≤ (projectWindow (L d) (A d i)).val.card
      rw [hcard d i]
      exact hd i
  · exact hdiam.mono fun d hd i j x hx y hy => by
      obtain ⟨x', hx', rfl⟩ := mem_projectWindow_val hx
      obtain ⟨y', hy', rfl⟩ := mem_projectWindow_val hy
      exact le_trans (Nat.cast_le.mpr (torusDist_reduce_le hG d (L d) x' y'))
        (hd i j x' hx' y' hy')

end Parisi.PeriodicApproximation.Proofs
