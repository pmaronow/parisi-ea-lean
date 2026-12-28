module
public import Parisi.PinLikelihood.Statements.Images
public import Parisi.Core.Limits

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical
namespace Parisi
open Spatial

def plSingletonStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ) σ,
    (boltzmann H).toMeasure.real {σ} = Real.exp (H σ) / partition H

def plFixedStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ) (B : Finset V),
    pinned (boltzmann H) B =
      (boltzmann (H ∘ joinFixed B (fun _ => true))).map (joinFixed B (fun _ => true))

def plBoltzmannShiftStatement : Prop :=
  plSingletonStatement →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H K : Spin V → ℝ) (c : ℝ),
    (∀ σ, H σ = K σ + c) → boltzmann H = boltzmann K

def plPinnedConstantStatement : Prop :=
  plFixedStatement → plBoltzmannShiftStatement → plSingletonStatement →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H K : Spin V → ℝ) (B : Finset V),
    (∀ σ ∈ pinEvent B, H σ - H (fun _ => true) = K σ - K (fun _ => true)) →
    pinned (boltzmann H) B = pinned (boltzmann K) B

variable {d : Dim} {L : Side}

def plEdgeSignStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (σ : Spin (Torus d L)), σ ∈ pinEvent B →
    ∀ e : Edge (Torus d L), (1 - plKeep B e) * (edgeSign σ e - 1) =
      ∑ y : Torus d L, if y ∉ B ∧ Sum.inr e ∈ incident B ∧ y ∈ e.val then
        sign (σ y) - 1 else 0

def plBondLoss (p : Parameters) (B : Finset (Torus d L)) (z : Noise (Torus d L))
    (σ : Spin (Torus d L)) : ℝ :=
  ∑ e : Edge (Torus d L), amplitudes p (torusK d L) (.inr e) * z (.inr e) *
    ((1 - plKeep B e) * (edgeSign σ e - 1))

def plFieldGain (p : Parameters) (B : Finset (Torus d L)) (z : Noise (Torus d L))
    (σ : Spin (Torus d L)) : ℝ :=
  ∑ y, plShift p B y z * (sign (σ y) - 1)

def plBoundaryIdentityStatement : Prop :=
  plEdgeSignStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (z : Noise (Torus d L))
    (σ : Spin (Torus d L)), σ ∈ pinEvent B → plBondLoss p B z σ = plFieldGain p B z σ

def plCenteredEnergyStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (z : Noise (Torus d L)) (σ : Spin (Torus d L)),
    profileEnergy p (torusK d L) z σ - profileEnergy p (torusK d L) z (fun _ => true) =
    (∑ y, Real.sqrt p.γ * z (.inl y) * (sign (σ y) - 1)) +
    ∑ e : Edge (Torus d L), amplitudes p (torusK d L) (.inr e) * z (.inr e) *
      (edgeSign σ e - 1)

def plEnergyChangeStatement : Prop :=
  plCenteredEnergyStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (z : Noise (Torus d L)) (σ : Spin (Torus d L)),
    let E := profileEnergy p (torusK d L)
    let τ : Spin (Torus d L) := fun _ => true
    (E z σ - E z τ) - (E (plT p B z) σ - E (plT p B z) τ) =
      plBondLoss p B z σ - plFieldGain p B z σ

def plG (p : Parameters) (B : Finset (Torus d L)) (i : System) :
    Env d L → Law (Spin (Torus d L)) :=
  (auxSpin p (torusK d L) (amp d L i B)).conditionPlus B

def plMeasurableGStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (i : System),
    Measurable (plG p B i)

def plPinnedInvariantStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (i : System)
    (z : Noise (Torus d L)) (τ : Tree d L),
    plG p B i (z,τ) = plG p B i (plT p B z,τ)

end Parisi
