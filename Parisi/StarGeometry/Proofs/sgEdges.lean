module
public import Parisi.StarGeometry.Statements.Design

namespace Parisi.StarGeometry.Proofs

private theorem sg_facts (hG : Parisi.Contracts.GeometryStatement) (dd : Dim) (LL : Side) :
    (∀ x y z : Torus dd LL, torusDist x z ≤ torusDist x y + torusDist y z) ∧
    (∀ x y : Torus dd LL, y ∈ (neighbors x).val ↔ torusDist x y = 1) := by
  unfold Parisi.Contracts.GeometryStatement at hG
  have h := (hG dd).2.2 LL
  have hGD : Parisi.GraphDistance (torusDist (d := dd) (L := LL)) := h.1
  unfold Parisi.GraphDistance at hGD
  exact ⟨hGD.2.2.1, fun x y => (h.2.2.2.1 x).2 y⟩

private theorem sg_tri (hG : Parisi.Contracts.GeometryStatement) (dd : Dim) (LL : Side)
    (x y z : Torus dd LL) : torusDist x z ≤ torusDist x y + torusDist y z :=
  (sg_facts hG dd LL).1 x y z

private theorem sg_neighbor (hG : Parisi.Contracts.GeometryStatement) (dd : Dim) (LL : Side)
    (x : Torus dd LL) (a : Axis dd) : torusDist x (x + axis a) = 1 := by
  refine ((sg_facts hG dd LL).2 x (x + axis a)).1 ?_
  unfold neighbors
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))

private theorem sg_radius_axis (hG : Parisi.Contracts.GeometryStatement) (dd : Dim) (LL : Side)
    (a : Axis dd) : Parisi.Spatial.radius (axis a : Torus dd LL) = 1 := by
  have h := sg_neighbor hG dd LL 0 a
  rw [zero_add] at h
  exact h

private theorem sg_radius_step (hG : Parisi.Contracts.GeometryStatement) (dd : Dim) (LL : Side)
    (z : Torus dd LL) (a : Axis dd) (hz : Parisi.Spatial.radius z = 1) :
    Parisi.Spatial.radius (z + axis a) ≤ 2 := by
  have htri := sg_tri hG dd LL 0 z (z + axis a)
  have h1 := sg_neighbor hG dd LL z a
  unfold Parisi.Spatial.radius at hz ⊢
  rw [h1, hz] at htri
  omega

private theorem sg_form {n m : ℕ} (dd : Dim) (LL : Side) (p : Fin n → Axis dd)
    (q : Fin m → Axis dd) (j : Fin m) (x : Torus dd LL)
    (hx : x ∈ sgStar (sgRefs LL p) q j) :
    x = axis (q j) ∨ ∃ a : Axis dd, x = axis (q j) + axis a := by
  unfold sgStar at hx
  rcases Finset.mem_insert.mp hx with h | h
  · exact Or.inl h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
    unfold sgRefs at hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
    exact Or.inr ⟨p i, rfl⟩
  · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp h
    exact Or.inr ⟨q l, rfl⟩

public theorem sgEdges : Parisi.sgEdgesStatement := by
  unfold Parisi.sgEdgesStatement
  intro hG d L m n p q j
  show (axis (q j) : Torus d L) ∈ sgStar (sgRefs L p) q j ∧
    (∀ x ∈ sgStar (sgRefs L p) q j, x ≠ (axis (q j) : Torus d L) →
      torusDist (axis (q j) : Torus d L) x = 1) ∧
    (∀ x ∈ sgStar (sgRefs L p) q j, Parisi.Spatial.radius x ≤ 2)
  refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
  · intro x hx hne
    rcases sg_form d L p q j x hx with h | ⟨a, rfl⟩
    · exact absurd h hne
    · exact sg_neighbor hG d L (axis (q j)) a
  · intro x hx
    rcases sg_form d L p q j x hx with h | ⟨a, rfl⟩
    · have h1 := sg_radius_axis hG d L (q j)
      rw [h]
      omega
    · exact sg_radius_step hG d L (axis (q j)) a (sg_radius_axis hG d L (q j))

end Parisi.StarGeometry.Proofs
