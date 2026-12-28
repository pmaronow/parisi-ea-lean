module
public import Parisi.Spatial.Model
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
namespace Parisi
open Cascade Spatial Contracts

def AKGridStatement : Prop :=
  ∀ d : Dim, levels d = ⌈(kappa d)⁻¹⌉₊ ∧ 0 < delta d ∧ ValidLevels (exponent d) ∧
    (depth d : ℝ) * delta d < kappa d

def AKTwistMeasStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Vec d L) (σ : Spin (Torus d L)) (α : Leaves d),
    Measurable fun τ : Tree d L => twist a (leafField τ α) σ

def AKCountableIntegralStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] [Countable X]
    [MeasurableSingletonClass X] (w : Y → Law X), Measurable w →
    ∀ f : Y → X → ℝ, (∀ x, Measurable fun y => f y x) →
      Measurable fun y => ∫ x, Real.exp (f y x) ∂(w y).toMeasure

def AKExtraMeasStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Vec d L) (σ : Spin (Torus d L)), Measurable fun τ => extra a τ σ

def AKEnergyMeasStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (K : Mat d L) (a : Vec d L) (σ : Spin (Torus d L)),
    Measurable fun ω => (auxSpin p K a).hamiltonian ω σ

def AKKernelStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (K : Mat d L) (a : Vec d L) (B : Finset (Torus d L)),
    Measurable ((auxSpin p K a).conditionPlus B) ∧
    ∀ ω, 0 < ((auxSpin p K a).realized ω).toMeasure.real (pinEvent B)

def AKLeafGood {d : Dim} {L : Side} (a : Vec d L) (τ : Tree d L) : Prop :=
  ∀ σ, Integrable (fun α => Real.exp (twist a (leafField τ α) σ)) τ.1.toMeasure ∧
    0 < extra a τ σ

def AKGoodStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Vec d L), ∀ᵐ τ ∂treeLaw d L, AKLeafGood a τ

open scoped Classical in
def AKPinnedAtomStatement : Prop :=
  SpinKernelStatement →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ) (B : Finset V) (σ : Spin V),
      (pinned (boltzmann H) B).toMeasure.real {σ} =
        (if σ ∈ pinEvent B then Real.exp (H σ) else 0) /
          (∑ s, if s ∈ pinEvent B then Real.exp (H s) else 0)

open scoped Classical in
def AKMarginalStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (K : Mat d L) (a : Vec d L)
    (B : Finset (Torus d L)) (ω : Env d L), AKLeafGood a ω.2 →
    let mass := fun σ => if σ ∈ pinEvent B then
        ∫ α, Real.exp (profileEnergy p K ω.1 σ + twist a (leafField ω.2 α) σ) ∂ω.2.1.toMeasure
      else 0
    0 < ∑ σ, mass σ ∧ ∀ σ, ((auxSpin p K a).conditionPlus B ω).toMeasure.real {σ} =
      mass σ / ∑ s, mass s

end Parisi
