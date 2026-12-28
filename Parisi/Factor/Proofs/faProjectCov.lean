module
public import Parisi.Factor.Statements.Transfer

namespace Parisi.Factor.Proofs

open MeasureTheory

public theorem faProjectCov : Parisi.faProjectCovStatement := by
  intro V _ _ p K n F φ Q π i hs hTr hE
  have hT : Integrable (Parisi.faTerm p K F φ i) Q.toMeasure := (hTr i).2.1
  have hC : Parisi.Local.factorCov p K i F φ =
      ∫ ω, Parisi.faTerm p K F φ i ω ∂Q.toMeasure := (hTr i).2.2
  rw [hC, ← ContinuousLinearMap.integral_comp_comm π hT]
  unfold Parisi.faRealCov
  rw [(hs i).2.2]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hEω := hE ω
  dsimp only
  rw [hEω, ← Complex.real_smul, map_smul, smul_eq_mul]
  rfl

end Parisi.Factor.Proofs
