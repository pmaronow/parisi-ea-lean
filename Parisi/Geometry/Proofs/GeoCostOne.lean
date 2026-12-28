module
public import Parisi.Geometry.Statements.Incidence

namespace Parisi.Geometry.Proofs

private theorem val_eq_one_imp {n : ℕ} [NeZero n] (x : ZMod n) (h : x.val = 1) : x = 1 := by
  calc x = ((x.val : ℕ) : ZMod n) := (ZMod.natCast_zmod_val x).symm
    _ = 1 := by rw [h]; simp

public theorem GeoCostOne : Parisi.GeoCostOneStatement := by
  unfold Parisi.GeoCostOneStatement
  intro L h1 h2 a b
  constructor
  · intro h
    unfold Parisi.geoCost at h
    have hcase : (a - b).val = 1 ∨ (b - a).val = 1 := by omega
    rcases hcase with hx | hy
    · have hx' : a - b = 1 := val_eq_one_imp _ hx
      right
      linear_combination -hx'
    · have hy' : b - a = 1 := val_eq_one_imp _ hy
      left
      linear_combination hy'
  · intro h
    unfold Parisi.geoCost
    rcases h with hb | hb
    · have e1 : a - b = -1 := by rw [hb]; ring
      have e2 : b - a = 1 := by rw [hb]; ring
      rw [e1, e2, h2, h1]
      have := L.property
      omega
    · have e1 : a - b = 1 := by rw [hb]; ring
      have e2 : b - a = -1 := by rw [hb]; ring
      rw [e1, e2, h2, h1]
      have := L.property
      omega

end Parisi.Geometry.Proofs
