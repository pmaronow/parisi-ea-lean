module
public import Parisi.PeriodicCompactness.Statements.Coordinates

namespace Parisi.PeriodicCompactness.Proofs

private theorem pcTorus_step_dist {d : Parisi.Dim} {L : Parisi.Side}
    (hNb : ∀ x : Parisi.Torus d L, (Parisi.neighbors x).val.card = 2 * d.val ∧
      ∀ y, y ∈ (Parisi.neighbors x).val ↔ Parisi.torusDist x y = 1)
    (x : Parisi.Torus d L) (i : Parisi.Axis d) :
    Parisi.torusDist x (x + (Parisi.axis i : Parisi.Torus d L)) = 1 ∧
      Parisi.torusDist x (x - (Parisi.axis i : Parisi.Torus d L)) = 1 := by
  constructor
  · have hmem : x + (Parisi.axis i : Parisi.Torus d L) ∈ (Parisi.neighbors x).val := by
      unfold Parisi.neighbors
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact ((hNb x).2 _).mp hmem
  · have hmem : x - (Parisi.axis i : Parisi.Torus d L) ∈ (Parisi.neighbors x).val := by
      unfold Parisi.neighbors
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact ((hNb x).2 _).mp hmem

private theorem pcTorus_off {d : Parisi.Dim} {L : Parisi.Side}
    (hD : Parisi.GraphDistance (Parisi.torusDist (d := d) (L := L)))
    (hNb : ∀ x : Parisi.Torus d L, (Parisi.neighbors x).val.card = 2 * d.val ∧
      ∀ y, y ∈ (Parisi.neighbors x).val ↔ Parisi.torusDist x y = 1)
    (x : Parisi.Torus d L) (i : Parisi.Axis d) :
    ¬(pcPair (pcTorusSteps d L) (x, i)).IsDiag := by
  intro h
  have hEq : x = x + (Parisi.axis i : Parisi.Torus d L) := by
    have h0 := h
    unfold pcPair pcTorusSteps at h0
    exact Sym2.mk_isDiag_iff.mp h0
  have hdist := (pcTorus_step_dist hNb x i).1
  rw [← hEq] at hdist
  have hzero : Parisi.torusDist x x = 0 := (hD.1 x x).mpr rfl
  rw [hzero] at hdist
  exact Nat.zero_ne_one hdist

private theorem pcTorus_pos {d : Parisi.Dim} {L : Parisi.Side}
    (hNb : ∀ x : Parisi.Torus d L, (Parisi.neighbors x).val.card = 2 * d.val ∧
      ∀ y, y ∈ (Parisi.neighbors x).val ↔ Parisi.torusDist x y = 1) (i : Parisi.Axis d) :
    torusK d L 0 (pcTorusSteps d L i) = (2 * (d.val : ℝ))⁻¹ := by
  have h1 := (pcTorus_step_dist hNb 0 i).1
  rw [zero_add] at h1
  simp only [torusK, pcTorusSteps, h1, ↓reduceIte]

private theorem pcTorus_neg {d : Parisi.Dim} {L : Parisi.Side}
    (hNb : ∀ x : Parisi.Torus d L, (Parisi.neighbors x).val.card = 2 * d.val ∧
      ∀ y, y ∈ (Parisi.neighbors x).val ↔ Parisi.torusDist x y = 1) (i : Parisi.Axis d) :
    torusK d L 0 (-pcTorusSteps d L i) = (2 * (d.val : ℝ))⁻¹ := by
  have h2 := (pcTorus_step_dist hNb 0 i).2
  rw [zero_sub] at h2
  simp only [torusK, pcTorusSteps, h2, ↓reduceIte]

public theorem pcTorusDirections : Parisi.pcTorusDirectionsStatement := by
  unfold Parisi.pcTorusDirectionsStatement
  intro hG d L
  obtain ⟨hD, -, -, hNb, -, -, -, hInj⟩ := (hG d).2.2 L
  exact ⟨pcTorus_off hD hNb, hInj, pcTorus_pos hNb, pcTorus_neg hNb⟩

end Parisi.PeriodicCompactness.Proofs
