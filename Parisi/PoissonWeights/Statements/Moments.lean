module
public import Parisi.PoissonWeights.Statements.Reindex

@[expose] public section
noncomputable section
open MeasureTheory OAI.IsingPerceptron
open scoped ENNReal
namespace Parisi.PoissonWeights
open Cascade

def ExponentsStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ), ValidLevels m → CascadeExponents r (pad m)

def MomentAdapterStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ), CascadeExponents r (pad m) →
    (∀ᵐ t ∂(rawCascadeLaw r (pad m)).toMeasure,
      0 < rawTreeTotal r t ∧ rawTreeTotal r t < ∞) ∧
    (∀ b : ℝ, 0 < b → (∀ i, b < m i) →
      Integrable (fun t => (rawTreeTotal r t).toReal ^ b)
        (rawCascadeLaw r (pad m)).toMeasure) ∧
    ∀ b : ℝ, 0 < b → Integrable (fun t => ((rawTreeTotal r t).toReal)⁻¹ ^ b)
      (rawCascadeLaw r (pad m)).toMeasure

def LogAdapterStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ), CascadeExponents r (pad m) →
    MeasurePreserving (raw r) (forestLaw m).toMeasure (rawCascadeLaw r (pad m)).toMeasure →
    (∀ ω, totalMass m ω = rawTreeTotal r (raw r ω)) →
    Integrable (fun ω => (Real.log (totalMass m ω).toReal)^2) (forestLaw m).toMeasure

def PowerStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ), ValidLevels m →
    (∀ᵐ ω ∂(forestLaw m).toMeasure, 0 < totalMass m ω ∧ totalMass m ω < ∞) ∧
    (∀ b : ℝ, 0 < b → (∀ i, b < m i) →
      Integrable (fun ω => (totalMass m ω).toReal ^ b) (forestLaw m).toMeasure) ∧
    ∀ b : ℝ, 0 < b →
      Integrable (fun ω => ((totalMass m ω).toReal)⁻¹ ^ b) (forestLaw m).toMeasure

def LogStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ), ValidLevels m →
    Integrable (fun ω => (Real.log (totalMass m ω).toReal)^2) (forestLaw m).toMeasure ∧
    Integrable (fun ω => Real.log (totalMass m ω).toReal) (forestLaw m).toMeasure

def DrawStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ), ValidLevels m →
    Measurable (fun ω => replicas (weights m ω)) ∧
    ∀ᵐ ω ∂(forestLaw m).toMeasure,
      MeasurePreserving (fun x : ℕ → Branches r => fun i => encode r (x i))
        (replicas (weights m ω)).toMeasure
        (Measure.infinitePi fun _ : ℕ => labeledLeafLaw r (pack r ω))

end Parisi.PoissonWeights
