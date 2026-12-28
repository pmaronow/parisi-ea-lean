module
public import Parisi.Sensitivity.Statements.Energy

namespace Parisi.Sensitivity.Proofs

open Parisi.Local

private theorem sensMovingDiff_of_affine
    (A B : ℝ → ℝ) (s dA dB : ℝ) (E : ℝ → ℝ)
    (hA : HasDerivAt A dA s) (hB : HasDerivAt B dB s)
    (hE : E = fun r => A r + (r - s) * B r) :
    HasDerivAt E (dA + B s) s := by
  have hlin : HasDerivAt (fun r : ℝ => r - s) 1 s := (hasDerivAt_id s).sub_const s
  have hsum := hA.add (hlin.mul hB)
  rw [hE]
  refine hsum.congr_deriv ?_
  ring

public theorem SensMovingDiffStep : Parisi.SensMovingDiffStepStatement := by
  intro hFixed hTest hIBP hAffine V _ _ a d hd s
  have hW := hTest V (sensBonds (sensLine a d s))
  have hD := hTest V d
  have hA := hFixed V a d _ _ hW s
  have hB := hFixed V a d _ _ hD s
  have hE : (fun r => sensEnergyAt (sensLine a d r)) =
      fun r => sensObs (sensLine a d r) (lin (sensBonds (sensLine a d s))) +
        (r - s) * sensObs (sensLine a d r) (lin d) :=
    funext fun r => hAffine hIBP V a d hd s r
  exact sensMovingDiff_of_affine _ _ s _ _ _ hA hB hE

end Parisi.Sensitivity.Proofs
