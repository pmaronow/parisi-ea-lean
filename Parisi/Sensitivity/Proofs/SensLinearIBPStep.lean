module
public import Parisi.Sensitivity.Statements.Basic

namespace Parisi.Sensitivity.Proofs

private lemma sensAvg_lin_eq {V : Type} [Fintype V] [DecidableEq V]
    (a w z : Parisi.Noise V) :
    Parisi.sensAvg a (Parisi.Local.lin w) z =
      ∑ j, w j * (z j * Parisi.sensMag a j z) := by
  unfold Parisi.sensAvg Parisi.sensMag Parisi.sensThermal Parisi.Local.lin
    Parisi.Local.gaugeNoise
  simp only [Finset.mul_sum]
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => ?_
  ring

public theorem SensLinearIBPStep : Parisi.SensLinearIBPStepStatement := by
  unfold Parisi.SensLinearIBPStepStatement Parisi.SensMagRegularStatement
    Parisi.SensIBPStatement Parisi.SensLinearIBPStatement
  intro hReg hIBP V _ _ a w
  unfold Parisi.sensObs
  simp only [sensAvg_lin_eq]
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_const_mul, hIBP V a j]
    ring
  · intro j _
    exact ((hReg V a j).2.2.2.1).const_mul (w j)

end Parisi.Sensitivity.Proofs
