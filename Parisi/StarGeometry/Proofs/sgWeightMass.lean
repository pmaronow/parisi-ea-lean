module
public import Parisi.StarGeometry.Statements.Moments

namespace Parisi.StarGeometry.Proofs

private theorem torusK_nonneg' (d : Parisi.Dim) (L : Parisi.Side) (x y : Parisi.Torus d L) :
    0 ≤ Parisi.torusK d L x y := by
  unfold Parisi.torusK
  split_ifs <;> positivity

private theorem sgWeight_abs_le' (d : Parisi.Dim) (L : Parisi.Side) (z : Parisi.Torus d L) :
    |Parisi.sgWeight z| ≤ Parisi.torusK d L 0 z + Parisi.torusK d L (Parisi.Spatial.unit d L) z := by
  unfold Parisi.sgWeight
  have h0 := torusK_nonneg' d L 0 z
  have h1 := torusK_nonneg' d L (Parisi.Spatial.unit d L) z
  rw [abs_le]
  constructor <;> linarith

public theorem sgWeightMass : Parisi.sgWeightMassStatement := by
  unfold Parisi.sgWeightMassStatement
  intro d L hK
  have hsum0 : ∑ z, Parisi.torusK d L 0 z = 1 := hK 0
  have hsum1 : ∑ z, Parisi.torusK d L (Parisi.Spatial.unit d L) z = 1 := hK (Parisi.Spatial.unit d L)
  have hA : ∑ z ∈ Parisi.sgNeighbors d L, |Parisi.sgWeight z| ≤
      ∑ z ∈ Parisi.sgNeighbors d L,
        (Parisi.torusK d L 0 z + Parisi.torusK d L (Parisi.Spatial.unit d L) z) :=
    Finset.sum_le_sum fun z _ => sgWeight_abs_le' d L z
  have hB : ∑ z ∈ Parisi.sgNeighbors d L,
        (Parisi.torusK d L 0 z + Parisi.torusK d L (Parisi.Spatial.unit d L) z) =
      ∑ z ∈ Parisi.sgNeighbors d L, Parisi.torusK d L 0 z +
        ∑ z ∈ Parisi.sgNeighbors d L, Parisi.torusK d L (Parisi.Spatial.unit d L) z :=
    Finset.sum_add_distrib
  have hC : ∑ z ∈ Parisi.sgNeighbors d L, Parisi.torusK d L 0 z ≤ ∑ z, Parisi.torusK d L 0 z :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun z _ _ => torusK_nonneg' d L 0 z
  have hD : ∑ z ∈ Parisi.sgNeighbors d L, Parisi.torusK d L (Parisi.Spatial.unit d L) z ≤
      ∑ z, Parisi.torusK d L (Parisi.Spatial.unit d L) z :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun z _ _ => torusK_nonneg' d L (Parisi.Spatial.unit d L) z
  linarith

end Parisi.StarGeometry.Proofs
