module
public import Parisi.Guerra.Statements.Coordinates
public import Parisi.Cascade.Data

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Cascade

def GuerraFieldEvalStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] (f : ℝ → ℝ),
    Integrable f (gaussianReal 0 p.γ.toNNReal) → ∀ i : V,
    Integrable (fun h => f (h i)) (guerraFields p V) ∧
    (∫ h, f (h i) ∂guerraFields p V) = ∫ y, f y ∂gaussianReal 0 p.γ.toNNReal

def GuerraMeanRuleStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [Nonempty V]
    (F : V → (V → ℝ) → ℝ) (m c : ℝ),
    (∀ i, Integrable (F i) (guerraFields p V) ∧ (∫ h, F i h ∂guerraFields p V) = m) →
    Integrable (fun h => mean (fun i => F i h) - c) (guerraFields p V) ∧
    (∫ h, mean (fun i => F i h) - c ∂guerraFields p V) = m - c

def guerraTrial (p : Parameters) (ν : OrderLaw) {V : Type} [Fintype V] (h : V → ℝ) : ℝ :=
  mean (fun i => phi p ν (h i)) - p.t / 4 * (1 - moment ν 2)

def GuerraTrialIntegralStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [Nonempty V] (ν : OrderLaw),
    Integrable (guerraTrial p ν) (guerraFields p V) ∧
    (∫ h, guerraTrial p ν h ∂guerraFields p V) = functional p ν

def GuerraAtomicStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (ν : OrderLaw), finiteLaw ν → pressure p (skK V) ≤ functional p ν

end Parisi
