module
public import Parisi.Susceptibility.Statements.Cube

namespace Parisi.Susceptibility.Proofs

private theorem coord_natAbs_le {d : Dim} {r : ℕ} {z : Lattice d}
    (hz : z ∈ Fintype.piFinset fun _ : Axis d => Finset.Icc (-(r : ℤ)) (r : ℤ)) (i : Axis d) :
    (z i).natAbs ≤ r := by
  have h := Fintype.mem_piFinset.mp hz i
  rw [Finset.mem_Icc] at h
  have h2 : |z i| ≤ (r : ℤ) := abs_le.mpr h
  rw [Int.abs_eq_natAbs] at h2
  exact_mod_cast h2

public theorem chiCubeDistance : Parisi.chiCubeDistanceStatement := by
  unfold Parisi.chiCubeDistanceStatement
  intro d r z hz
  unfold Parisi.chiPuncturedCube at hz
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hz
  refine ⟨hne, ?_⟩
  unfold Parisi.latticeDist
  simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg]
  calc ∑ i, (z i).natAbs ≤ ∑ _i : Axis d, r :=
        Finset.sum_le_sum fun i _ => coord_natAbs_le hmem i
    _ = d.val * r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end Parisi.Susceptibility.Proofs
