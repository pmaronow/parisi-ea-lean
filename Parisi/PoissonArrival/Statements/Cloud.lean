module
public import Parisi.Cascade.Data
public import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.ChildLabel

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace Parisi.PoissonArrival
open Parisi.Cascade
open OAI.IsingPerceptron hiding cloudSum

def CellProductStatement : Prop :=
  ∀ a : ℝ, (arrivals a).toMeasure = labeledPoissonLaw (cell a) ∧
    (∀ n : ℕ, MeasurePreserving (fun e : Cloud => (e n).1)
      (arrivals a).toMeasure (poissonMeasure (cell a n).mass)) ∧
    ∀ᵐ e ∂(arrivals a).toMeasure, ∀ n, (cell a n).mass = 0 → (e n).1 = 0

def ComponentIdentityStatement : Prop :=
  ∀ a : ℝ, intensity a = powerIntensity a ∧
    cell a = intensityComponents (powerIntensity a)

def LabeledPushStatement : Prop :=
  ∀ a : ℝ, a ∈ Ioo (0 : ℝ) 1 →
    MeasurePreserving (labeledPoissonMeasure (E := ℝ))
      (labeledPoissonLaw (intensityComponents (powerIntensity a))) (poissonLaw (intensity a))

def CountingLawStatement : Prop :=
  ∀ a : ℝ, a ∈ Ioo (0 : ℝ) 1 →
    MeasurePreserving (labeledPoissonMeasure (E := ℝ))
      (arrivals a).toMeasure (poissonLaw (intensity a)) ∧
    ∀ᵐ e ∂(arrivals a).toMeasure, ∀ n, (cell a n).mass = 0 → (e n).1 = 0

def OccupiedIntegralStatement : Prop :=
  ∀ f : ℝ → ℝ, Measurable f → ∀ e : Cloud,
    (∫⁻ x, ENNReal.ofReal (f x) ∂labeledPoissonMeasure e) = cloudSum f e

def CloudTransportStatement : Prop :=
  ∀ a : ℝ, a ∈ Ioo (0 : ℝ) 1 → ∀ f : ℝ → ℝ, Measurable f →
    Measurable (cloudSum f) ∧
    ∀ g : ℝ≥0∞ → ℝ≥0∞, Measurable g →
      (∫⁻ e, g (cloudSum f e) ∂(arrivals a).toMeasure) =
        ∫⁻ ν, g (∫⁻ x, ENNReal.ofReal (f x) ∂ν) ∂poissonLaw (intensity a)

end Parisi.PoissonArrival
