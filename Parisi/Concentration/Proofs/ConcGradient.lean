module
public import Parisi.Concentration.Statements.Entropy
public import Parisi.Vendor.LSI.FormalizeSampling.Foundations.BakryEmeryGeneralPi

namespace Parisi.Concentration.Proofs

public theorem ConcGradient : Parisi.ConcGradientStatement := by
  unfold Parisi.ConcGradientStatement
  intro n Z L hyp x
  have h1 : fderiv ℝ Z x (fun i => fderiv ℝ Z x (Pi.single i 1)) =
      Parisi.Local.energyGrad Z x :=
    (_root_.FormalizeSampling.BakryEmeryGeneralPi.clm_apply_grad (fderiv ℝ Z x)).trans rfl
  have h2 : Parisi.Local.sqNorm (fun i => fderiv ℝ Z x (Pi.single i 1)) =
      Parisi.Local.energyGrad Z x := rfl
  have h3 := hyp x (fun i => fderiv ℝ Z x (Pi.single i 1))
  rw [h1, h2] at h3
  rcases le_or_gt (Parisi.Local.energyGrad Z x) 0 with hE | hE
  · exact hE.trans (sq_nonneg L)
  · have h4 : Parisi.Local.energyGrad Z x * Parisi.Local.energyGrad Z x ≤
        L ^ 2 * Parisi.Local.energyGrad Z x := by
      simpa only [sq] using h3
    nlinarith [h4, hE]

end Parisi.Concentration.Proofs
