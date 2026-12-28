module
public import Parisi.SpectralMoments.Statements.Symmetry

namespace Parisi.SpectralMoments.Proofs

open Parisi.Spatial

private theorem smFTChange_sum (d : Dim) (L : Side) (U : Torus d L → Torus d L)
    (hU : Function.Bijective U)
    (hw : ∀ k x, wave (U k) (-(U x)) = wave k (-x))
    (v : Vec d L) (k : Torus d L) :
    ∑ x, ((v ∘ U) x : ℂ) * wave k (-x) = ∑ y, (v y : ℂ) * wave (U k) (-y) := by
  apply Fintype.sum_bijective U hU
  intro x
  simp only [Function.comp_apply, hw k x]

public theorem SmFTChange : Parisi.SmFTChangeStatement := by
  intro d L U hU hw v k
  unfold Parisi.Spatial.ft
  rw [smFTChange_sum d L U hU hw v k]

end Parisi.SpectralMoments.Proofs
