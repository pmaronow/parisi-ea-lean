module
public import Parisi.PinRemoval.Statements.Marks
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical
namespace Parisi
open Spatial Cascade Contracts

namespace PinRemoval
variable {d : Dim} {L : Side}

abbrev Weights (d : Dim) := Law (Leaves d)
abbrev Inputs (d : Dim) (L : Side) := Noise (Torus d L)

def box (S : Finset (Leaves d)) : Finset (Leaves d) := insert (fun _ => 0) S

def retained (S : Finset (Leaves d)) (w : Weights d) : ℝ :=
  ∑ a ∈ box S, w.toMeasure.real {a}

def cutWeight (S : Finset (Leaves d)) (w : Weights d) (a : ↥(box S)) : ℝ :=
  if retained S w = 0 then (if a.val = (fun _ => 0) then 1 else 0)
  else w.toMeasure.real {a.val}

def fixedMass (p : Parameters) (P : Finset (Torus d L)) (z : Inputs d L)
    (σ : Spin (Torus d L)) : ℝ :=
  if σ ∈ pinEvent P then Real.exp (profileEnergy p (torusK d L) z σ) else 0

def baseMass (p : Parameters) (P : Finset (Torus d L)) (S : Finset (Leaves d))
    (z : Inputs d L) (w : Weights d) (u : Pair d L (box S)) : ℝ :=
  fixedMass p P z u.1 * cutWeight S w u.2

def pairTest (S : Finset (Leaves d)) (n : ℕ) (F : DisorderTest d L)
    (z : Inputs d L) (t : Fin n → Pair d L (box S)) : ℝ :=
  F z (fill n (fun a => (t a).1))

def cutMass (p : Parameters) (P B : Finset (Torus d L)) (S : Finset (Leaves d))
    (ω : Env d L) : Pair d L (box S) → ℝ :=
  tilted (box S) B (baseMass p P S ω.1 ω.2.1) ω.2.2

def cutValue (p : Parameters) (P B : Finset (Torus d L)) (S : Finset (Leaves d))
    (n : ℕ) (F : DisorderTest d L) (ω : Env d L) : ℝ :=
  testSum (normed (cutMass p P B S ω)) (pairTest S n F ω.1)

def cutMean (p : Parameters) (P B : Finset (Torus d L)) (S : Finset (Leaves d))
    (n : ℕ) (F : DisorderTest d L) : ℝ :=
  ∫ ω, cutValue p P B S n F ω ∂ambient d L

def cost (n : ℕ) (B : Finset (Torus d L)) : ℝ :=
  3 * (n : ℝ)^2 * B.card * kappa d

end PinRemoval
open PinRemoval

def pinRemovalWeightStatement : Prop :=
  ∀ (d : Dim) (S : Finset (Leaves d)) (w : Weights d), Good (cutWeight S w)

def pinRemovalBaseStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (P : Finset (Torus d L)) (S : Finset (Leaves d))
    (z : Inputs d L) (w : Weights d),
    Good (cutWeight S w) → Good (baseMass p P S z w)

def pinRemovalTiltStatement : Prop :=
  ∀ (U : Type) [Fintype U] (q g : U → ℝ), Good q →
    PM (normed (fun u => q u * Real.exp (g u)))

def pinRemovalEnvelopeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (F : DisorderTest d L) (z : Inputs d L),
    0 ≤ envelope n F z ∧
    ∀ t : Fin n → Spin (Torus d L), |F z (fill n t)| ≤ envelope n F z

def pinRemovalCutBoundStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (P B : Finset (Torus d L)) (S : Finset (Leaves d))
    (n : ℕ) (F : DisorderTest d L) (ω : Env d L),
    |cutValue p P B S n F ω| ≤ envelope n F ω.1

def pinRemovalWeightMeasStatement : Prop :=
  ∀ (d : Dim) (S : Finset (Leaves d)) (a : ↥(box S)),
    Measurable (fun w : Weights d => cutWeight S w a)

def pinRemovalMassMeasStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (P B : Finset (Torus d L)) (S : Finset (Leaves d)),
    (∀ a, Measurable (fun w : Weights d => cutWeight S w a)) →
    ∀ u, Measurable (fun ω : Env d L => cutMass p P B S ω u)

def pinRemovalValueMeasStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (P B : Finset (Torus d L)) (S : Finset (Leaves d))
    (n : ℕ) (F : DisorderTest d L), Measurable (Function.uncurry F) →
    (∀ u, Measurable (fun ω : Env d L => cutMass p P B S ω u)) →
    Measurable (cutValue p P B S n F)

def pinRemovalCutMeasStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (P B : Finset (Torus d L)) (S : Finset (Leaves d))
    (n : ℕ) (F : DisorderTest d L), Measurable (Function.uncurry F) →
    Measurable (cutValue p P B S n F)

def pinRemovalLiftStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f g : X × Y → ℝ) (M : X → ℝ) (K : ℝ),
    Measurable f → Measurable g → Integrable M μ →
    (∀ a, |f a| ≤ M a.1) → (∀ a, |g a| ≤ M a.1) →
    (∀ x, |(∫ y, f (x,y) ∂ν) - ∫ y, g (x,y) ∂ν| ≤ K * M x) →
    |(∫ a, f a ∂μ.prod ν) - ∫ a, g a ∂μ.prod ν| ≤ K * ∫ x, M x ∂μ

def pinRemovalConditionalStatement : Prop :=
  HeatStatement → ∀ (p : Parameters) (d : Dim) (L : Side)
    (P B : Finset (Torus d L)) (S : Finset (Leaves d)) (n : ℕ) (F : DisorderTest d L),
    0 < delta d → (depth d : ℝ) * delta d < kappa d → 1 ≤ n →
    ∀ (z : Inputs d L) (w : Weights d),
      |(∫ m, cutValue p P ∅ S n F (z,w,m) ∂(marks d L).toMeasure) -
        ∫ m, cutValue p P B S n F (z,w,m) ∂(marks d L).toMeasure| ≤ cost n B * envelope n F z

def pinRemovalTreeStatement : Prop :=
  HeatStatement → ∀ (p : Parameters) (d : Dim) (L : Side)
    (P B : Finset (Torus d L)) (S : Finset (Leaves d)) (n : ℕ) (F : DisorderTest d L),
    0 < delta d → (depth d : ℝ) * delta d < kappa d → 1 ≤ n →
    Measurable (Function.uncurry F) → ∀ z : Inputs d L,
      |(∫ τ, cutValue p P ∅ S n F (z,τ) ∂treeLaw d L) -
        ∫ τ, cutValue p P B S n F (z,τ) ∂treeLaw d L| ≤ cost n B * envelope n F z

def pinRemovalCutStatement : Prop :=
  HeatStatement → ∀ (p : Parameters) (d : Dim) (L : Side)
    (P B : Finset (Torus d L)) (S : Finset (Leaves d)) (n : ℕ) (F : DisorderTest d L),
    0 < delta d → (depth d : ℝ) * delta d < kappa d → 1 ≤ n →
    Measurable (Function.uncurry F) →
    let μ := (iid (Features (Torus d L))).toMeasure
    Integrable (envelope n F) μ →
    |cutMean p P ∅ S n F - cutMean p P B S n F| ≤ cost n B * ∫ z, envelope n F z ∂μ

end Parisi
