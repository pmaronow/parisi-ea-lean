module
public import Parisi.TaylorExpansion.Statements.Growth

namespace Parisi.TaylorExpansion.Proofs

private theorem tayK_valid (d : Parisi.Dim) (L : Parisi.Side)
    (hD : Parisi.GraphDistance (Parisi.torusDist (d := d) (L := L))) :
    Parisi.ValidProfile (Parisi.torusK d L) := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x => ?_⟩
  · unfold Parisi.torusK
    rw [hD.2.1 x y]
  · unfold Parisi.torusK
    split_ifs
    · positivity
    · exact le_rfl
  · have h0 : Parisi.torusDist (d := d) (L := L) x x = 0 := (hD.1 x x).2 rfl
    unfold Parisi.torusK
    simp [h0]

private theorem tayK_row (d : Parisi.Dim) (L : Parisi.Side)
    (hN : ∀ x : Parisi.Torus d L, (Parisi.neighbors x).val.card = 2 * d.val ∧
      ∀ y, y ∈ (Parisi.neighbors x).val ↔ Parisi.torusDist x y = 1)
    (x : Parisi.Torus d L) :
    ∑ z, Parisi.torusK d L x z = 1 := by
  have hmem : ∀ z : Parisi.Torus d L, Parisi.torusK d L x z =
      if z ∈ (Parisi.neighbors x).val then (2 * (d.val : ℝ))⁻¹ else 0 := by
    intro z
    unfold Parisi.torusK
    simp only [(hN x).2 z]
  have hden : (2 * (d.val : ℝ)) ≠ 0 := by
    have hpos : (0 : ℝ) < (d.val : ℝ) := Nat.cast_pos.mpr d.property
    positivity
  rw [Finset.sum_congr rfl fun z _ => hmem z, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, (hN x).1]
  push_cast
  exact mul_inv_cancel₀ hden

private theorem tayK_shift (d : Parisi.Dim) (L : Parisi.Side)
    (hT : ∀ x y z : Parisi.Torus d L,
      Parisi.torusDist (x + z) (y + z) = Parisi.torusDist x y)
    (x y z : Parisi.Torus d L) :
    Parisi.torusK d L (x + z) (y + z) = Parisi.torusK d L x y := by
  unfold Parisi.torusK
  rw [hT x y z]

private theorem tayK_radius (d : Parisi.Dim) (L : Parisi.Side)
    (hD : Parisi.GraphDistance (Parisi.torusDist (d := d) (L := L)))
    (x y : Parisi.Torus d L) (h : Parisi.torusK d L x y ≠ 0) :
    Parisi.Spatial.radius y ≤ Parisi.Spatial.radius x + 1 := by
  have h1 : Parisi.torusDist (d := d) (L := L) x y = 1 := by
    by_contra hc
    apply h
    unfold Parisi.torusK
    simp [hc]
  have htri := hD.2.2.1 0 x y
  rw [h1] at htri
  unfold Parisi.Spatial.radius
  exact htri

private theorem tayK_radius_zero (d : Parisi.Dim) (L : Parisi.Side)
    (hD : Parisi.GraphDistance (Parisi.torusDist (d := d) (L := L))) :
    Parisi.Spatial.radius (0 : Parisi.Torus d L) = 0 := by
  unfold Parisi.Spatial.radius
  exact (hD.1 0 0).2 rfl

public theorem TayGKernel : Parisi.TayGKernelStatement := by
  unfold Parisi.TayGKernelStatement
  intro hG d L
  have hL := (hG d).2.2 L
  unfold Parisi.tayGKernel
  exact ⟨tayK_valid d L hL.1, tayK_row d L hL.2.2.2.1, tayK_shift d L hL.2.2.2.2.1,
    tayK_radius d L hL.1, tayK_radius_zero d L hL.1⟩

end Parisi.TaylorExpansion.Proofs
