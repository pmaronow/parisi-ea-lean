module
public import Parisi.MomentBound.Statements.Rows

namespace Parisi.MomentBound.Proofs

open Parisi

private lemma unit_self (d : Dim) (L : Side) :
    Spatial.unit d L ⟨0, d.property⟩ = 1 := by
  simp [Spatial.unit, Parisi.axis]

private lemma unit_ne (d : Dim) (L : Side) (j : Axis d) (hj : j ≠ ⟨0, d.property⟩) :
    Spatial.unit d L j = 0 := by
  unfold Spatial.unit Parisi.axis
  simp only [hj, ↓reduceIte]

private lemma one_le_val_neg_one (L : Side) [Fact (1 < L.val)] :
    1 ≤ (-1 : ZMod L.val).val := by
  have h : 0 < (-1 : ZMod L.val).val :=
    ZMod.val_pos.mpr (neg_ne_zero.mpr one_ne_zero)
  omega

private lemma unit_ne_zero (d : Dim) (L : Side) [Fact (1 < L.val)] :
    Spatial.unit d L ≠ 0 := by
  intro h
  have h' := congrFun h ⟨0, d.property⟩
  rw [unit_self, Pi.zero_apply] at h'
  exact one_ne_zero h'

private lemma radius_unit (d : Dim) (L : Side) [Fact (1 < L.val)] :
    Spatial.radius (Spatial.unit d L) = 1 := by
  unfold Spatial.radius Parisi.torusDist
  rw [Finset.sum_eq_single (⟨0, d.property⟩ : Axis d)]
  · simp only [Pi.zero_apply, zero_sub, sub_zero, unit_self, ZMod.val_one]
    rw [min_comm]
    exact min_eq_left (one_le_val_neg_one L)
  · intro j _ hj
    simp [unit_ne d L j hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma lengthSq_unit (d : Dim) (L : Side) [Fact (1 < L.val)] :
    Spatial.lengthSq (Spatial.unit d L) = 1 := by
  unfold Spatial.lengthSq
  rw [Finset.sum_eq_single (⟨0, d.property⟩ : Axis d)]
  · have hle : (1 : ℝ) ≤ ((-1 : ZMod L.val).val : ℝ) := by
      exact_mod_cast one_le_val_neg_one L
    simp only [unit_self, ZMod.val_one, Nat.cast_one]
    rw [min_eq_left hle]
    norm_num
  · intro j _ hj
    simp [unit_ne d L j hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma radius_zero (d : Dim) (L : Side) :
    Spatial.radius (0 : Torus d L) = 0 := by
  simp [Spatial.radius, Parisi.torusDist]

public theorem MbUnit : Parisi.MbUnitStatement := by
  unfold Parisi.MbUnitStatement Parisi.mbUnit
  intro d L
  have : Fact (1 < L.val) := ⟨by have := L.property; omega⟩
  exact ⟨unit_ne_zero d L, radius_unit d L, lengthSq_unit d L, radius_zero d L⟩

end Parisi.MomentBound.Proofs
