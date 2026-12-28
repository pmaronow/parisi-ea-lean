module
public import Parisi.Local.Retention
public import Mathlib.InformationTheory.KullbackLeibler.Basic

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
namespace Parisi

abbrev sfNormal (s : ℝ) : Measure ℝ := gaussianReal 0 s.toNNReal

def sfQuadratic (γ u x : ℝ) : ℝ :=
  ((1 / γ - 1 / (γ + u)) * x ^ 2 - Real.log (1 + u / γ)) / 2

def sfCost (γ u : ℝ) : ℝ := (u / γ - Real.log (1 + u / γ)) / 2

def sfDensityRatioStatement : Prop :=
  ∀ (s t : ℝ), 0 < s → 0 < t →
    sfNormal s ≪ sfNormal t ∧
    llr (sfNormal s) (sfNormal t) =ᵐ[sfNormal s] fun x =>
      Real.log (gaussianPDFReal 0 s.toNNReal x / gaussianPDFReal 0 t.toNNReal x)

def sfLogRatioStatement : Prop :=
  ∀ (γ u : ℝ), 0 < γ → 0 ≤ u → ∀ x : ℝ,
    Real.log (gaussianPDFReal 0 (γ + u).toNNReal x / gaussianPDFReal 0 γ.toNNReal x) =
      sfQuadratic γ u x

def sfGaussianSquareStatement : Prop :=
  ∀ s : ℝ, 0 ≤ s →
    Integrable (fun x : ℝ => x ^ 2) (sfNormal s) ∧
    (∫ x : ℝ, x ^ 2 ∂sfNormal s) = s

def sfIntegrateQuadStatement : Prop :=
  ∀ (γ u : ℝ), 0 < γ → 0 ≤ u → ∀ (P : Measure ℝ) [IsProbabilityMeasure P],
    Integrable (fun x : ℝ => x ^ 2) P → (∫ x : ℝ, x ^ 2 ∂P) = γ + u →
    Integrable (sfQuadratic γ u) P ∧ (∫ x, sfQuadratic γ u x ∂P) = sfCost γ u

def sfLikelihoodStatement : Prop :=
  ∀ (γ u : ℝ), 0 < γ → 0 ≤ u →
    let P := sfNormal (γ + u)
    let Q := sfNormal γ
    P ≪ Q ∧ Integrable (llr P Q) P ∧ (∫ x, llr P Q x ∂P) = sfCost γ u

def sfScalarKLStatement : Prop :=
  ∀ (γ u : ℝ), 0 < γ → 0 ≤ u →
    klDiv (sfNormal (γ + u)) (sfNormal γ) = ENNReal.ofReal (sfCost γ u)

def sfLogBoundStatement : Prop :=
  ∀ x : ℝ, 0 ≤ x → x - Real.log (1 + x) ≤ x ^ 2 / 2

def sfUnitBoundStatement : Prop :=
  ∀ (γ u : ℝ), 0 < γ → 0 ≤ u → sfCost γ u ≤ u ^ 2 / (4 * γ ^ 2)

end Parisi
