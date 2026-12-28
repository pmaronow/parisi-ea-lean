module
public import Parisi.Geometry.Statements.Incidence

namespace Parisi.Geometry.Proofs

private theorem geoAxis_self {d : Dim} {L : Side} (i : Axis d) :
    (axis i : Axis d → ZMod L.val) i = 1 := by
  simp [axis]

private theorem geoAxis_ne {d : Dim} {L : Side} {i j : Axis d} (h : j ≠ i) :
    (axis i : Axis d → ZMod L.val) j = 0 := by
  simp [axis, h]

private theorem geoMove_pos_apply {d : Dim} {L : Side} (x : Torus d L) (i j : Axis d) :
    Parisi.geoMove x (true, i) j = x j + axis i j := by
  simp [Parisi.geoMove]

private theorem geoMove_neg_apply {d : Dim} {L : Side} (x : Torus d L) (i j : Axis d) :
    Parisi.geoMove x (false, i) j = x j - axis i j := by
  simp [Parisi.geoMove]

public theorem GeoMoveCoordinates : Parisi.GeoMoveCoordinatesStatement := by
  intro d L x y
  constructor
  · rintro ⟨i, hi, hj⟩
    rcases hi with hi | hi
    · refine ⟨(true, i), ?_⟩
      funext j
      rw [geoMove_pos_apply]
      by_cases h : j = i
      · rw [h, geoAxis_self, hi]
      · rw [geoAxis_ne h, add_zero]
        exact hj j h
    · refine ⟨(false, i), ?_⟩
      funext j
      rw [geoMove_neg_apply]
      by_cases h : j = i
      · rw [h, geoAxis_self, hi]
      · rw [geoAxis_ne h, sub_zero]
        exact hj j h
  · rintro ⟨s, rfl⟩
    obtain ⟨b, i⟩ := s
    cases b with
    | false =>
      refine ⟨i, Or.inr ?_, ?_⟩
      · rw [geoMove_neg_apply, geoAxis_self]
      · intro j h
        rw [geoMove_neg_apply, geoAxis_ne h, sub_zero]
    | true =>
      refine ⟨i, Or.inl ?_, ?_⟩
      · rw [geoMove_pos_apply, geoAxis_self]
      · intro j h
        rw [geoMove_pos_apply, geoAxis_ne h, add_zero]

end Parisi.Geometry.Proofs
