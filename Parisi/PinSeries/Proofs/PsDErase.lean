module
public import Parisi.PinSeries.Statements.Derivatives

namespace Parisi.PinSeries.Proofs

private theorem psDErase_core {d : Parisi.Dim} {L : Parisi.Side}
    (K : Parisi.Spatial.Mat d L) (v : Parisi.Spatial.Vec d L)
    (x y : Parisi.Torus d L)
    (hK : ∀ z, 0 ≤ K x z) (hsum : (∑ z, K x z) = 1) (hv : ∀ z, |v z| ≤ 1) :
    |Parisi.Spatial.act K v x - K x y * v y| ≤ 1 := by
  classical
  have hsplit : (∑ z ∈ Finset.univ.erase y, K x z * v z) + K x y * v y
      = Parisi.Spatial.act K v x :=
    Finset.sum_erase_add _ _ (Finset.mem_univ y)
  have hrest : Parisi.Spatial.act K v x - K x y * v y
      = ∑ z ∈ Finset.univ.erase y, K x z * v z := by
    linarith
  rw [hrest]
  calc |∑ z ∈ Finset.univ.erase y, K x z * v z|
      ≤ ∑ z ∈ Finset.univ.erase y, |K x z * v z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ Finset.univ.erase y, K x z := by
        apply Finset.sum_le_sum
        intro z _
        rw [abs_mul, abs_of_nonneg (hK z)]
        exact mul_le_of_le_one_right (hK z) (hv z)
    _ ≤ ∑ z, K x z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun z _ _ => hK z)
    _ = 1 := hsum

public theorem PsDErase : Parisi.PsDEraseStatement := by
  intro d L K v x y hK hsum hv
  exact psDErase_core K v x y hK hsum hv

end Parisi.PinSeries.Proofs
