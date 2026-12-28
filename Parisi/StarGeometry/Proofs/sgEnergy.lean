module
public import Parisi.StarGeometry.Statements.Sampling

namespace Parisi.StarGeometry.Proofs

open MeasureTheory Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem measurable_profileEnergy_env (p : Parameters)
    (K : Profile (Torus d L)) (s : Spin (Torus d L)) :
    Measurable (fun ω : Env d L => profileEnergy p K ω.1 s) := by
  unfold profileEnergy amplitudeEnergy
  refine Finset.measurable_sum _ (fun e _ => ?_)
  exact ((measurable_const.mul ((measurable_pi_apply e).comp measurable_fst)).mul
    measurable_const)

private theorem measurable_log_extra_env (a : Vec d L) (s : Spin (Torus d L))
    (hextra : Measurable (fun τ => extra a τ s)) :
    Measurable (fun ω : Env d L => Real.log (extra a ω.2 s)) :=
  Real.measurable_log.comp (hextra.comp measurable_snd)

public theorem sgEnergy : Parisi.sgEnergyStatement := by
  intro p d L a s hextra
  show Measurable (fun ω : Env d L =>
    profileEnergy p (torusK d L) ω.1 s + Real.log (extra a ω.2 s))
  exact (measurable_profileEnergy_env p (torusK d L) s).add
    (measurable_log_extra_env a s hextra)

end Parisi.StarGeometry.Proofs
