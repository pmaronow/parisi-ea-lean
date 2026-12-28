module
public import Parisi.GrowingComparison.Statements.Root

namespace Parisi.GrowingComparison.Proofs

private theorem gcNbCard {d : Dim} {L : Side} (hG : Parisi.Contracts.GeometryStatement)
    (x : Parisi.Torus d L) : (Parisi.neighbors x).val.card = 2 * d.val :=
  (((hG d).2.2 L).2.2.2.1 x).1

private theorem gcNbRadiusZero {d : Dim} {L : Side} (hG : Parisi.Contracts.GeometryStatement)
    {z : Parisi.Torus d L} (hz : z ∈ (Parisi.neighbors (0 : Parisi.Torus d L)).val) :
    Parisi.Spatial.radius z ≤ 2 := by
  have h : Parisi.torusDist (0 : Parisi.Torus d L) z = 1 :=
    ((((hG d).2.2 L).2.2.2.1 (0 : Parisi.Torus d L)).2 z).mp hz
  show Parisi.torusDist (0 : Parisi.Torus d L) z ≤ 2
  omega

private theorem gcNbRadiusUnit {d : Dim} {L : Side} (hG : Parisi.Contracts.GeometryStatement)
    (hU : Parisi.Spatial.radius (Parisi.Spatial.unit d L) = 1)
    {z : Parisi.Torus d L} (hz : z ∈ (Parisi.neighbors (Parisi.Spatial.unit d L)).val) :
    Parisi.Spatial.radius z ≤ 2 := by
  have h1 : Parisi.torusDist (Parisi.Spatial.unit d L) z = 1 :=
    ((((hG d).2.2 L).2.2.2.1 (Parisi.Spatial.unit d L)).2 z).mp hz
  have h0 : Parisi.torusDist (0 : Parisi.Torus d L) (Parisi.Spatial.unit d L) = 1 := hU
  have htri : Parisi.torusDist (0 : Parisi.Torus d L) z ≤
      Parisi.torusDist (0 : Parisi.Torus d L) (Parisi.Spatial.unit d L) +
        Parisi.torusDist (Parisi.Spatial.unit d L) z :=
    ((((hG d).2.2 L).1).2.2.1) 0 (Parisi.Spatial.unit d L) z
  show Parisi.torusDist (0 : Parisi.Torus d L) z ≤ 2
  omega

private theorem gcNeighborData_bounds (hG : Parisi.Contracts.GeometryStatement) (d : Dim)
    (L : Side) (hD : Parisi.gcDirection d L) :
    (∀ z ∈ (Parisi.neighbors (0 : Parisi.Torus d L)).val, Parisi.Spatial.radius z ≤ 2) ∧
    (∀ z ∈ (Parisi.neighbors (Parisi.Spatial.unit d L)).val, Parisi.Spatial.radius z ≤ 2) ∧
    (((Parisi.neighbors (0 : Parisi.Torus d L)).val.card : ℝ) +
        ((Parisi.neighbors (Parisi.Spatial.unit d L)).val.card : ℝ)) *
      |1 / (4 * d.val : ℝ)| ≤ 1 := by
  obtain ⟨_, hU, _⟩ := hD
  refine ⟨fun z hz => gcNbRadiusZero hG hz, fun z hz => gcNbRadiusUnit hG hU hz, ?_⟩
  rw [gcNbCard hG (0 : Parisi.Torus d L), gcNbCard hG (Parisi.Spatial.unit d L)]
  have hd : (0 : ℝ) < (d.val : ℝ) := Nat.cast_pos.mpr (PNat.pos d)
  have hcast : ((2 * d.val : ℕ) : ℝ) = 2 * (d.val : ℝ) := by push_cast; ring
  have hpos : (0 : ℝ) < 1 / (4 * (d.val : ℝ)) := div_pos one_pos (by linarith)
  have h4 : (4 * (d.val : ℝ)) ≠ 0 := by linarith
  have key : (2 * (d.val : ℝ) + 2 * (d.val : ℝ)) * (1 / (4 * (d.val : ℝ))) = 1 := by
    rw [show (2 * (d.val : ℝ) + 2 * (d.val : ℝ)) = 4 * (d.val : ℝ) by ring]
    exact mul_one_div_cancel h4
  rw [hcast, abs_of_pos hpos]
  exact le_of_eq key

public theorem gcNeighborData : Parisi.gcNeighborDataStatement := by
  unfold Parisi.gcNeighborDataStatement
  intro hG d L hD
  exact gcNeighborData_bounds hG d L hD

end Parisi.GrowingComparison.Proofs
