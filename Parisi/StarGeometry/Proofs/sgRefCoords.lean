module
public import Parisi.StarGeometry.Statements.Design

namespace Parisi.StarGeometry.Proofs

private theorem axis_apply_of_ne {d : Dim} {L : Side} {i j : Axis d} (h : j ≠ i) :
    (Parisi.axis i : Torus d L) j = 0 := by
  simp [Parisi.axis, h]

public theorem sgRefCoords : Parisi.sgRefCoordsStatement := by
  intro d L m n p q hfresh w hw
  obtain ⟨_, _, hp0, _, hpq⟩ := hfresh
  unfold Parisi.sgRefs at hw
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨?_, fun j => ?_⟩
  · apply axis_apply_of_ne
    intro h
    have hv := congrArg Fin.val h
    exact hp0 i hv.symm
  · exact axis_apply_of_ne (hpq i j).symm

end Parisi.StarGeometry.Proofs
