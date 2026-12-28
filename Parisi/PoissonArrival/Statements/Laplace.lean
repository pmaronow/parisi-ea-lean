module
public import Parisi.Cascade.Data
public import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.PoissonCloud

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace Parisi.PoissonArrival
open Parisi.Cascade
open OAI.IsingPerceptron hiding cloudSum

def ExpMinusStatement : Prop :=
  Measurable expMinus ∧ ∀ s : ℝ≥0∞, expMinus s = ENNReal.ofReal (negExp s)

def RealLaplaceStatement : Prop :=
  ∀ a : ℝ, a ∈ Ioo (0 : ℝ) 1 → ∀ f : ℝ → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
    Integrable (fun ν => negExp (∫⁻ x, ENNReal.ofReal (f x) ∂ν)) (poissonLaw (intensity a)) ∧
    (∫ ν, negExp (∫⁻ x, ENNReal.ofReal (f x) ∂ν) ∂poissonLaw (intensity a)) =
      negExp (∫⁻ x, ENNReal.ofReal (1 - Real.exp (-f x)) ∂intensity a)

def MeasureLaplaceStatement : Prop :=
  ∀ a : ℝ, a ∈ Ioo (0 : ℝ) 1 → ∀ f : ℝ → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
    (∫⁻ ν, expMinus (∫⁻ x, ENNReal.ofReal (f x) ∂ν) ∂poissonLaw (intensity a)) =
      expMinus (∫⁻ x, ENNReal.ofReal (1 - Real.exp (-f x)) ∂intensity a)

end Parisi.PoissonArrival
