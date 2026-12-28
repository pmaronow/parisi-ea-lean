module
public import Parisi.PinProducts.Statements.Edges

namespace Parisi.PinProducts.Proofs

private theorem force_eq_of_not_mem {d : Dim} {L : Side} (B A : Finset (Torus d L))
    (σ : Spin (Torus d L)) (z : Torus d L) (hz : z ∉ A) :
    Parisi.PP.force B A σ z = Parisi.PP.force B ∅ σ z := by
  unfold Parisi.PP.force
  by_cases hb : z ∈ B
  · simp [hb, hz]
  · simp [hb]

private theorem force_mem_eq_false {d : Dim} {L : Side} (B A : Finset (Torus d L))
    (σ : Spin (Torus d L)) (z : Torus d L) (hb : z ∈ B) (ha : z ∈ A) :
    Parisi.PP.force B A σ z = false := by
  simp [Parisi.PP.force, hb, ha]

private theorem force_empty_eq_true {d : Dim} {L : Side} (B : Finset (Torus d L))
    (σ : Spin (Torus d L)) (z : Torus d L) (hb : z ∈ B) :
    Parisi.PP.force B ∅ σ z = true := by
  simp [Parisi.PP.force, hb]

private theorem sign_false_eq : Parisi.sign false = -1 := by
  simp [Parisi.sign]

private theorem sign_true_eq : Parisi.sign true = 1 := by
  simp [Parisi.sign]

public theorem PPEBoundarySlope : Parisi.PPEBoundarySlopeStatement := by
  unfold Parisi.PPEBoundarySlopeStatement
  intro d L B k S σ c x y i hcov hsub hx hy hc hfeat
  unfold Parisi.PP.Cover at hcov
  obtain ⟨_, hdisj, _⟩ := hcov
  have hxT : x ∈ Parisi.PP.total S :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
  have hxB : x ∈ B := hsub hxT
  have hyS : ∀ l, y ∉ S l := fun l hl =>
    hy (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, hl⟩)
  have hxS : ∀ l, l ≠ i → x ∉ S l := by
    intro l hl hxl
    exact Finset.disjoint_left.mp (hdisj i l (Ne.symm hl)) hx hxl
  unfold Parisi.PP.slope
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [Parisi.PP.delta, hc, ↓reduceIte, hfeat]
    have ex : Parisi.PP.force B (S i) (σ i) x = false :=
      force_mem_eq_false B (S i) (σ i) x hxB hx
    have gx : Parisi.PP.force B ∅ (σ i) x = true :=
      force_empty_eq_true B (σ i) x hxB
    have ey : Parisi.PP.force B (S i) (σ i) y = Parisi.PP.force B ∅ (σ i) y :=
      force_eq_of_not_mem B (S i) (σ i) y (hyS i)
    rw [ex, gx, ey, sign_false_eq, sign_true_eq]
    ring
  · intro l _ hl
    simp only [Parisi.PP.delta, hc, ↓reduceIte, hfeat]
    have ex : Parisi.PP.force B (S l) (σ l) x = Parisi.PP.force B ∅ (σ l) x :=
      force_eq_of_not_mem B (S l) (σ l) x (hxS l hl)
    have ey : Parisi.PP.force B (S l) (σ l) y = Parisi.PP.force B ∅ (σ l) y :=
      force_eq_of_not_mem B (S l) (σ l) y (hyS l)
    rw [ex, ey, sub_self]

end Parisi.PinProducts.Proofs
