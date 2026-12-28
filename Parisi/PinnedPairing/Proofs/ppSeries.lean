module
public import Parisi.PinnedPairing.Statements.Expectations

namespace Parisi.PinnedPairing.Proofs

private theorem swappedProfile_zero_zero {d : Parisi.Dim} {L : Parisi.Side}
    (s : Parisi.Torus d L) :
    Parisi.Spatial.swappedProfile 0 s 0 = Parisi.torusK d L := by
  funext z w
  simp [Parisi.Spatial.swappedProfile]

private theorem along_zero_zero {d : Parisi.Dim} {L : Parisi.Side}
    (p : Parisi.Parameters) (i : Parisi.Spatial.System) (B : Finset (Parisi.Torus d L))
    (s : Parisi.Torus d L) (F : Parisi.Spatial.Test d L) :
    Parisi.Spatial.along p i B 0 s F 0 = Parisi.Spatial.expect p i B F := by
  unfold Parisi.Spatial.along Parisi.Spatial.expect
  rw [swappedProfile_zero_zero]

private theorem iteratedDerivWithin_zero_apply (f : ℝ → ℝ) (s : Set ℝ) (x : ℝ) :
    iteratedDerivWithin 0 f s x = f x := by
  rw [iteratedDerivWithin_zero]

private theorem unit_ne_zero_of_geometry {d : Parisi.Dim} {L : Parisi.Side}
    (h : Parisi.ppGeometry d L) :
    Parisi.Spatial.unit d L ≠ 0 := by
  unfold Parisi.ppGeometry at h
  exact h.1.1

public theorem ppSeries : Parisi.ppSeriesStatement := by
  unfold Parisi.ppSeriesStatement
  intro d L p i B C n U hgeom hlaw hn hU
  have hs : Parisi.Spatial.unit d L ≠ 0 := unit_ne_zero_of_geometry hgeom
  have hθ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  unfold Parisi.Spatial.pinLaw at hlaw
  have hS := (hlaw n U hn hU 0 (Parisi.Spatial.unit d L) hs 0 hθ).2.2.1 0
  simp only [iteratedDerivWithin_zero_apply, along_zero_zero] at hS
  exact hS

end Parisi.PinnedPairing.Proofs
