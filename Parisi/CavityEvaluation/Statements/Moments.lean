module
public import Parisi.CavityEvaluation.Statements.Transfer

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Parisi
open Parisi.Cascade Parisi.Contracts

def ceExp (a y : ℝ) := Real.exp (a * y)

def ceEnvelope (y : ℝ) := ceExp 2 y + ceExp (-2) y

def ceBudget (ν : Law ℝ) := ∫ y, ceEnvelope y ∂ν.toMeasure

def ceOneLawStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (R : Overlaps C), Gram R →
    ∃ v : ℝ≥0, (v : ℝ) ≤ p.t * C ∧
      MeasurePreserving (fun x : Fin 1 → ℝ => x 0) (ceBlock p 1 R) (gaussianReal 0 v)

def ceScalarExpStatement : Prop :=
  ∀ (v : ℝ≥0) (a : ℝ), a ^ 2 = 4 →
    Integrable (ceExp a) (gaussianReal 0 v) ∧
    (∫ y, ceExp a y ∂gaussianReal 0 v) = Real.exp (2 * (v : ℝ))

def ceBlockExpStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (P : Law (Overlaps C)), GramLaw P →
    ∀ a : ℝ, a ^ 2 = 4 →
      let F := fun x : Fin 1 → ℝ => ceExp a (x 0)
      (∀ᵐ R ∂P.toMeasure, Integrable F (ceBlock p 1 R)) ∧
      Integrable (fun R => ∫ x, F x ∂ceBlock p 1 R) P.toMeasure ∧
      (∫ R, ∫ x, F x ∂ceBlock p 1 R ∂P.toMeasure) ≤ Real.exp (2 * p.t * C)

def ceExpMixtureStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (P : Law (Overlaps C)) (Q : Law (Law ℝ)),
    GramLaw P → GaussianBlocks p P Q → ∀ a : ℝ, a ^ 2 = 4 →
      (∀ᵐ ν ∂Q.toMeasure, Integrable (ceExp a) ν.toMeasure) ∧
      Integrable (fun ν => ∫ y, ceExp a y ∂ν.toMeasure) Q.toMeasure ∧
      (∫ ν, ∫ y, ceExp a y ∂ν.toMeasure ∂Q.toMeasure) ≤ Real.exp (2 * p.t * C)

def ceEnvelopeMixtureStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (P : Law (Overlaps C)) (Q : Law (Law ℝ)),
    GramLaw P → GaussianBlocks p P Q →
      (∀ᵐ ν ∂Q.toMeasure, Integrable ceEnvelope ν.toMeasure) ∧
      Integrable ceBudget Q.toMeasure ∧
      (∫ ν, ceBudget ν ∂Q.toMeasure) ≤ 2 * Real.exp (2 * p.t * C)

end Parisi
