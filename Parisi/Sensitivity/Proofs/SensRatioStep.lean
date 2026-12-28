module
public import Parisi.Sensitivity.Statements.Site

namespace Parisi.Sensitivity.Proofs

private theorem partition_pos_of {W : Type} [Fintype W] [DecidableEq W]
    (H : Parisi.Spin W → ℝ) : 0 < Parisi.partition H :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private theorem boltz_integral {W : Type} [Fintype W] [DecidableEq W]
    (hK : Parisi.Contracts.SpinKernelStatement) (hF : Parisi.SensFiniteLawStatement)
    (a z : Parisi.Noise W) (g : Parisi.Spin W → ℝ) :
    (∫ τ, g τ ∂(Parisi.boltzmann (Parisi.amplitudeEnergy a z)).toMeasure) =
      (∑ τ, Real.exp (Parisi.amplitudeEnergy a z τ) * g τ) /
        Parisi.partition (Parisi.amplitudeEnergy a z) := by
  refine (hF hK W a z g).trans ?_
  unfold Parisi.sensThermal Parisi.Local.spinWeight
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ => by ring

public theorem SensRatioStep : Parisi.SensRatioStepStatement := by
  unfold Parisi.SensRatioStepStatement Parisi.SensRatioStatement
  intro hPin hSplit hFin hKern p V _ _ K hValid i h z
  have hI : (∫ τ, 2 * Real.cosh (h + Parisi.Local.incident p K i (Parisi.sensProject i z).2 τ)
      ∂((Parisi.deleteSite p K i).realized (Parisi.sensProject i z).1).toMeasure) =
      (∑ τ, Real.exp (Parisi.profileEnergy p (Parisi.cavityProfile K i) (Parisi.sensProject i z).1 τ) *
        (2 * Real.cosh (h + Parisi.Local.incident p K i (Parisi.sensProject i z).2 τ))) /
        Parisi.partition (Parisi.profileEnergy p (Parisi.cavityProfile K i) (Parisi.sensProject i z).1) :=
    boltz_integral hKern hFin (Parisi.amplitudes p (Parisi.cavityProfile K i))
      (Parisi.sensProject i z).1 (fun τ => 2 * Real.cosh (h + Parisi.Local.incident p K i (Parisi.sensProject i z).2 τ))
  have hS := hSplit hPin p V K hValid i h z
  have hN := partition_pos_of (Parisi.profileEnergy p K (Parisi.sensPin p i h z))
  have hZ := partition_pos_of (Parisi.profileEnergy p (Parisi.cavityProfile K i) (Parisi.sensProject i z).1)
  unfold Parisi.sensRatio Parisi.sensLog Parisi.sensDeletedLog
  rw [hI, ← hS, Real.log_div hN.ne' hZ.ne']

end Parisi.Sensitivity.Proofs
