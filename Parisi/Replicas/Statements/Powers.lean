module
public import Parisi.Replicas.Statements.Cylinders

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi

def RepPowerStatement : Prop :=
  ∀ (V : Type) [Countable V] (n : ℕ),
    Continuous (fun G : Law (Spin V) =>
      (Measure.pi (fun _ : Fin n => G.toMeasure)).toProbabilityMeasure)

def RepPrefixIntegralStatement : Prop :=
  ∀ (V : Type) [Countable V] (n : ℕ) (h : (Fin n → Spin V) → ℝ), Continuous h →
    ∀ G : Law (Spin V), Integrable h (Measure.pi (fun _ : Fin n => G.toMeasure)) ∧
    Integrable (fun σ => h (fun i => σ i.val)) (replicas G).toMeasure ∧
    (∫ σ, h (fun i => σ i.val) ∂(replicas G).toMeasure) =
      ∫ s, h s ∂Measure.pi (fun _ : Fin n => G.toMeasure)

end Parisi
