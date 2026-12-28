module
public import Parisi.TorusSpectrum.Statements.Symbols

namespace Parisi.TorusSpectrum.Proofs

private theorem identity_symm_ts {d : Dim} {L : Side} (x y : Torus d L) :
    Parisi.Spatial.identity d L x y = Parisi.Spatial.identity d L y x := by
  by_cases h : x = y
  · subst h
    rfl
  · have h' : y ≠ x := fun e => h e.symm
    simp only [Parisi.Spatial.identity]
    simp [h, h']

private theorem identity_add_ts {d : Dim} {L : Side} (x y z : Torus d L) :
    Parisi.Spatial.identity d L (x + z) (y + z) = Parisi.Spatial.identity d L x y := by
  by_cases h : x = y
  · subst h
    simp [Parisi.Spatial.identity]
  · have h' : x + z ≠ y + z := fun e => h (add_right_cancel e)
    simp only [Parisi.Spatial.identity]
    simp [h, h']

private theorem identity_neg_ts {d : Dim} {L : Side} (x y : Torus d L) :
    Parisi.Spatial.identity d L (-x) (-y) = Parisi.Spatial.identity d L x y := by
  by_cases h : x = y
  · subst h
    simp [Parisi.Spatial.identity]
  · have h' : -x ≠ -y := fun e => h (neg_inj.mp e)
    simp only [Parisi.Spatial.identity]
    simp [h, h']

private theorem low_spatial_ts {d : Dim} {L : Side}
    (h : Parisi.TSSpatial (Parisi.Spatial.high d L)) :
    Parisi.TSSpatial (Parisi.Spatial.low d L) := by
  unfold Parisi.TSSpatial at h ⊢
  obtain ⟨hs, ht, hi⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp only [Parisi.Spatial.low, Pi.sub_apply]
    rw [identity_symm_ts x y, hs x y]
  · intro x y z
    simp only [Parisi.Spatial.low, Pi.sub_apply]
    rw [identity_add_ts x y z, ht x y z]
  · intro x y
    simp only [Parisi.Spatial.low, Pi.sub_apply]
    rw [identity_neg_ts x y, hi x y]

private theorem centered_spatial_ts {d : Dim} {L : Side}
    (h : Parisi.TSSpatial (Parisi.Spatial.high d L)) :
    Parisi.TSSpatial (Parisi.Spatial.centered d L) := by
  unfold Parisi.TSSpatial at h ⊢
  obtain ⟨hs, ht, hi⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp only [Parisi.Spatial.centered]
    rw [hs x y]
  · intro x y z
    simp only [Parisi.Spatial.centered]
    rw [ht x y z]
  · intro x y
    simp only [Parisi.Spatial.centered]
    rw [hi x y]

public theorem TSOtherSpatial : Parisi.TSOtherSpatialStatement := by
  unfold Parisi.TSOtherSpatialStatement
  intro d L h
  exact ⟨low_spatial_ts h, centered_spatial_ts h⟩

end Parisi.TorusSpectrum.Proofs
