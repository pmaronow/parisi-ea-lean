module
public import Parisi.ComparisonRecursion.Statements.Telescope

namespace Parisi.ComparisonRecursion.Proofs

private theorem crMB_torus {d : Parisi.Dim} {L : Parisi.Side}
    (hG : Parisi.Contracts.GeometryStatement) :
    (∀ x y : Parisi.Torus d L, Parisi.torusDist x y = 0 ↔ x = y) ∧
    (∀ x y : Parisi.Torus d L, Parisi.torusDist x y = Parisi.torusDist y x) ∧
    (∀ x y z : Parisi.Torus d L, Parisi.torusDist x z ≤ Parisi.torusDist x y + Parisi.torusDist y z) ∧
    (∀ x y z : Parisi.Torus d L, Parisi.torusDist (x + z) (y + z) = Parisi.torusDist x y) := by
  obtain ⟨-, -, hL⟩ := hG d
  obtain ⟨hGD, -, -, -, htr, -, -, -⟩ := hL L
  obtain ⟨h1, h2, h3, -⟩ := hGD
  exact ⟨h1, h2, h3, htr⟩

public theorem CRMoveBuild : Parisi.CRMoveBuildStatement := by
  unfold Parisi.CRMoveBuildStatement
  intro hG d L B W Z _ _ R b w' hF hZB hZR hbZ hw'W hw'Z
  obtain ⟨hD0, hSym, hTri, hTr⟩ := crMB_torus (d := d) (L := L) hG
  obtain ⟨-, hWr, hWB, -, -, h0B, -, -⟩ := hF
  have hbB : b ∉ B := Finset.disjoint_left.mp hZB hbZ
  have hw'B : w' ∉ B := Finset.disjoint_left.mp hWB hw'W
  have hw1 : Parisi.torusDist 0 w' = 1 := hWr w' hw'W
  have hbR : Parisi.torusDist 0 b ≤ R := hZR b hbZ
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hbB h0B
  have hbpos : 1 ≤ Parisi.torusDist 0 b := by
    by_contra hcon
    have h0 : Parisi.torusDist 0 b = 0 := by omega
    exact hb0 ((hD0 0 b).mp h0).symm
  have hR1 : 1 ≤ R := le_trans hbpos hbR
  have e1 : b + (w' - b) = w' := by abel
  have e4 : b + b + (w' - b) = b + w' := by abel
  have hsd : Parisi.torusDist 0 (w' - b) = Parisi.torusDist b w' := by
    rw [← hTr 0 (w' - b) b, zero_add, sub_add_cancel]
  have hbw : Parisi.torusDist b (b + w') = Parisi.torusDist 0 w' := by
    rw [← hTr 0 w' b, zero_add, add_comm w' b]
  have htb0 : Parisi.torusDist b 0 = Parisi.torusDist 0 b := hSym b 0
  have hTri1 : Parisi.torusDist b w' ≤ Parisi.torusDist b 0 + Parisi.torusDist 0 w' :=
    hTri b 0 w'
  have hTri2 : Parisi.torusDist 0 (b + w') ≤ Parisi.torusDist 0 b + Parisi.torusDist b (b + w') :=
    hTri 0 b (b + w')
  have hrw : Parisi.Spatial.radius w' ≤ R := le_trans (le_of_eq hw1) hR1
  refine ⟨⟨?_, hbB, ?_, hbR, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h
    apply hw'Z
    rw [sub_eq_zero.mp h]
    exact hbZ
  · rw [e1]
    exact hw'B
  · rw [e1]
    exact hrw
  · show Parisi.torusDist 0 (w' - b) ≤ R + 1
    rw [hsd]
    omega
  · rw [e4]
    show Parisi.torusDist 0 (b + w') ≤ R + 1
    omega
  · exact Finset.disjoint_insert_left.mpr
      ⟨hw'B, Finset.disjoint_of_subset_left (Finset.erase_subset b Z) hZB⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · rw [h]
      exact hrw
    · exact hZR x (Finset.mem_of_mem_erase h)

end Parisi.ComparisonRecursion.Proofs
