module
public import Parisi.Geometry.Statements.Incidence

namespace Parisi.Geometry.Proofs

open Parisi

private theorem axis_inj_of_one_ne_zero {n : ℕ} {d : Dim} (h1 : (1 : ZMod n) ≠ 0)
    {i j : Axis d} (h : (axis i : Axis d → ZMod n) = axis j) : i = j := by
  by_contra hij
  have h3 : (1 : ZMod n) = 0 := by
    simpa [axis, hij] using congrFun h i
  exact h1 h3

private theorem axis_ne_neg_axis {n : ℕ} {d : Dim} (h1 : (1 : ZMod n) ≠ 0)
    (h2 : (1 : ZMod n) ≠ -1) {i j : Axis d}
    (h : (axis i : Axis d → ZMod n) = -axis j) : False := by
  by_cases hij : i = j
  · subst hij
    apply h2
    simpa [axis] using congrFun h i
  · apply h1
    simpa [axis, hij] using congrFun h i

private theorem mixed_false {n : ℕ} {d : Dim} (h1 : (1 : ZMod n) ≠ 0)
    (h2 : (1 : ZMod n) ≠ -1) (x : Axis d → ZMod n) {i j : Axis d}
    (h : x + axis i = x - axis j) : False := by
  have h0 : x + axis i = x + -axis j := by
    rw [h, sub_eq_add_neg]
  exact axis_ne_neg_axis h1 h2 (add_left_cancel h0)

public theorem GeoMoveInjective : Parisi.GeoMoveInjectiveStatement := by
  unfold Parisi.GeoMoveInjectiveStatement
  intro d L h1 h2 x
  rintro ⟨s, i⟩ ⟨t, j⟩ h
  cases s <;> cases t
  ·
    change x - axis i = x - axis j at h
    simp only [sub_eq_add_neg] at h
    have hij : i = j := axis_inj_of_one_ne_zero h1 (neg_inj.mp (add_left_cancel h))
    rw [hij]
  ·
    change x - axis i = x + axis j at h
    exact (mixed_false h1 h2 x h.symm).elim
  ·
    change x + axis i = x - axis j at h
    exact (mixed_false h1 h2 x h).elim
  ·
    change x + axis i = x + axis j at h
    have hij : i = j := axis_inj_of_one_ne_zero h1 (add_left_cancel h)
    rw [hij]

end Parisi.Geometry.Proofs
