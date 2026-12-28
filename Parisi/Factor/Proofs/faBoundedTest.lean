module
public import Parisi.Factor.Statements.Law

namespace Parisi.Factor.Proofs

public theorem faBoundedTest : Parisi.faBoundedTestStatement := by
  intro V _ _ p K Q f hJ hX hfm hf hcond
  unfold faJoint at hJ
  obtain ⟨_, _, κ, hκM, hκz, hQ⟩ := hJ
  have : ProbabilityTheory.IsMarkovKernel κ := hκM
  have hm : Measurable (fun ω => f (faX ω)) := hfm.comp hX
  have hint : MeasureTheory.Integrable (fun ω => f (faX ω)) Q.toMeasure :=
    (MeasureTheory.integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        show ‖f (faX ω)‖ ≤ 1
        rw [Real.norm_eq_abs]
        exact hf _)
  rw [hQ] at hint ⊢
  rw [MeasureTheory.Measure.integral_compProd hint]
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  dsimp only
  rw [hκz z]
  exact hcond z

end Parisi.Factor.Proofs
