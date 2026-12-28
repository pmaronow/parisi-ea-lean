module
public import Parisi.Factor.Statements.Transfer

namespace Parisi.Factor.Proofs

open MeasureTheory ProbabilityTheory

public theorem faFubini : Parisi.faFubiniStatement := by
  intro V hF hD p K n F φ Q i hJ hint hz
  unfold Parisi.faJoint at hJ
  obtain ⟨_, _, κ, hκM, hκ, hQ⟩ := hJ
  have := hκM
  rw [hQ] at hint
  have hiff := (Measure.integrable_compProd_iff hint.aestronglyMeasurable).mp hint
  constructor
  · unfold Parisi.Local.factorIntegrable
    refine ⟨hz, ?_⟩
    refine hiff.2.congr (ae_of_all _ fun x => ?_)
    exact (congrArg (fun m : Measure (ℕ → Parisi.Spin V) =>
      ∫ y, ‖Parisi.faTerm p K F φ i (x, y)‖ ∂m) (hκ x))
  · unfold Parisi.Local.factorCov
    rw [hQ, Measure.integral_compProd hint]
    congr 1
    funext z
    exact (congrArg (fun m : Measure (ℕ → Parisi.Spin V) =>
      ∫ y, Parisi.faTerm p K F φ i (z, y) ∂m) (hκ z)).symm

end Parisi.Factor.Proofs
