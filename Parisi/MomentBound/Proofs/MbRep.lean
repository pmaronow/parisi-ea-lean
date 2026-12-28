module
public import Parisi.MomentBound.Statements.Rows

namespace Parisi.MomentBound.Proofs

private lemma mb_ne_unit (d : Dim) (L : Side) (hU : mbUnit d L) (x : Torus d L) :
    x ≠ x + Spatial.unit d L := by
  obtain ⟨-, h2, -, h4⟩ := hU
  intro h
  have h6 : x + Spatial.unit d L = x + 0 := by
    rw [add_zero]
    exact h.symm
  have h5 : Spatial.unit d L = 0 := add_left_cancel h6
  rw [h5, h4] at h2
  omega

private lemma mb_pointwise (d : Dim) (L : Side) (x z : Torus d L)
    (hne : x ≠ x + Spatial.unit d L) (U : Torus d L → ℝ) :
    (torusK d L x z - torusK d L (x + Spatial.unit d L) z) * U z =
      mbCoeff x z * U z +
        (if z = x then (torusK d L x x - torusK d L (x + Spatial.unit d L) x) * U x else 0) +
        (if z = x + Spatial.unit d L then
          (torusK d L x (x + Spatial.unit d L) -
            torusK d L (x + Spatial.unit d L) (x + Spatial.unit d L)) *
            U (x + Spatial.unit d L)
        else 0) := by
  by_cases h1 : z = x
  · have h2 : ¬ z = x + Spatial.unit d L := fun h => hne (h1.symm.trans h)
    have hc : mbCoeff x z = 0 := by
      unfold mbCoeff
      exact ite_eq_left (Or.inl h1)
    rw [hc, ite_eq_left h1, ite_eq_right h2, h1]
    ring
  · by_cases h2 : z = x + Spatial.unit d L
    · have hc : mbCoeff x z = 0 := by
        unfold mbCoeff
        exact ite_eq_left (Or.inr h2)
      rw [hc, ite_eq_right h1, ite_eq_left h2, h2]
      ring
    · have hc : mbCoeff x z = torusK d L x z - torusK d L (x + Spatial.unit d L) z := by
        unfold mbCoeff
        exact ite_eq_right (not_or.mpr ⟨h1, h2⟩)
      rw [hc, ite_eq_right h1, ite_eq_right h2]
      ring

public theorem MbRep : Parisi.MbRepStatement := by
  intro d L hU hK
  obtain ⟨hdiag, hsymm, htrans⟩ := hK
  unfold mbRep
  intro σ x
  have hne : x ≠ x + Spatial.unit d L := mb_ne_unit d L hU x

  have hKxe : torusK d L x (x + Spatial.unit d L) = torusK d L 0 (Spatial.unit d L) := by
    have h := htrans 0 (Spatial.unit d L) x
    rw [zero_add, add_comm (Spatial.unit d L) x] at h
    exact h
  have hKex : torusK d L (x + Spatial.unit d L) x = torusK d L 0 (Spatial.unit d L) :=
    (hsymm (x + Spatial.unit d L) x).trans hKxe
  have hxx : torusK d L x x = 0 := (hdiag x).1
  have hee : torusK d L (x + Spatial.unit d L) (x + Spatial.unit d L) = 0 :=
    (hdiag (x + Spatial.unit d L)).1

  have hX : mbX d L σ x =
      (∑ y, torusK d L x y * u σ 0 1 y) -
        (∑ y, torusK d L (x + Spatial.unit d L) y * u σ 0 1 y) +
        torusK d L 0 (Spatial.unit d L) *
          (u σ 0 1 x - u σ 0 1 (x + Spatial.unit d L)) := rfl

  have hsum : ∑ z, (torusK d L x z - torusK d L (x + Spatial.unit d L) z) * u σ 0 1 z =
      ∑ z, (mbCoeff x z * u σ 0 1 z +
        (if z = x then (torusK d L x x - torusK d L (x + Spatial.unit d L) x) * u σ 0 1 x
          else 0) +
        (if z = x + Spatial.unit d L then
          (torusK d L x (x + Spatial.unit d L) -
            torusK d L (x + Spatial.unit d L) (x + Spatial.unit d L)) *
            u σ 0 1 (x + Spatial.unit d L)
        else 0)) :=
    Finset.sum_congr rfl (fun z _ => mb_pointwise d L x z hne (u σ 0 1))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have h1 : ∑ z, (if z = x then
      (torusK d L x x - torusK d L (x + Spatial.unit d L) x) * u σ 0 1 x else 0) =
      (torusK d L x x - torusK d L (x + Spatial.unit d L) x) * u σ 0 1 x := by
    simp
  have h2 : ∑ z, (if z = x + Spatial.unit d L then
      (torusK d L x (x + Spatial.unit d L) -
        torusK d L (x + Spatial.unit d L) (x + Spatial.unit d L)) *
        u σ 0 1 (x + Spatial.unit d L) else 0) =
      (torusK d L x (x + Spatial.unit d L) -
        torusK d L (x + Spatial.unit d L) (x + Spatial.unit d L)) *
        u σ 0 1 (x + Spatial.unit d L) := by
    simp
  rw [h1, h2, hxx, hKex, hee, hKxe] at hsum
  have hS : ∑ z, (torusK d L x z - torusK d L (x + Spatial.unit d L) z) * u σ 0 1 z =
      (∑ z, torusK d L x z * u σ 0 1 z) -
        (∑ z, torusK d L (x + Spatial.unit d L) z * u σ 0 1 z) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  rw [hX]
  linear_combination hsum - hS

end Parisi.MomentBound.Proofs
