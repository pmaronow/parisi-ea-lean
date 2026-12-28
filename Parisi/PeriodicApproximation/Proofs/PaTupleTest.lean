module
public import Parisi.PeriodicApproximation.Statements.Windows
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

namespace Parisi.PeriodicApproximation.Proofs

open MeasureTheory

private theorem tuple_integrable {V : Type} [Countable V] {k : ℕ}
    (A : Fin k → Parisi.Window V) (f : C(Fin k → Parisi.Arr, ℝ))
    (hwin : ∀ i, Continuous (Parisi.window (A i)))
    (μ : Measure (ℕ → Parisi.Spin V)) [IsFiniteMeasure μ] :
    Integrable (fun σ : ℕ → Parisi.Spin V => f fun i => Parisi.window (A i) σ) μ := by
  have hc : Continuous (fun σ : ℕ → Parisi.Spin V => f fun i => Parisi.window (A i) σ) :=
    f.continuous.comp (continuous_pi fun i => hwin i)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

public theorem PaTupleTest : Parisi.PaTupleTestStatement := by
  unfold Parisi.PaTupleTestStatement
  intro hw hr V _ k A f
  unfold Parisi.Contracts.WeakLawsStatement at hw
  unfold Parisi.Contracts.ReplicasStatement at hr
  have hBorel : BorelSpace (Parisi.Law (Parisi.Spin V)) := (hw.1 (Parisi.Spin V)).1
  have hwin : ∀ i, Continuous (Parisi.window (A i)) := fun i => (hr.2.2.2.1 V (A i)).1
  have hcont : Continuous (Parisi.jointEvaluation A f) :=
    ((hr.2.2.2.2.1 V k A (diracProba (diracProba (fun _ : V => false)))).2 f).1
  let H : BoundedContinuousFunction (Parisi.Law (Parisi.Spin V)) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨Parisi.jointEvaluation A f, hcont⟩
  refine ⟨H, fun G => rfl, fun G => tuple_integrable A f hwin _, fun P => ⟨H.integrable P.toMeasure, rfl⟩⟩

end Parisi.PeriodicApproximation.Proofs
