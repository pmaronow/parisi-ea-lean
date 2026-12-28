module
public import Parisi.Core.Limits

@[expose] public section
open MeasureTheory

namespace Parisi

def spinKernelPosStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ), 0 < partition H

def spinKernelEmptyStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ),
    IsEmpty V → (∀ σ, H σ = 0) → partition H = 1

def spinKernelAtomStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ), 0 < partition H →
    ∀ σ, (boltzmann H).toMeasure.real {σ} = Real.exp (H σ) / partition H

def spinKernelMassStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ),
    ∀ σ, (boltzmann H).toMeasure.real {σ} = Real.exp (H σ) / partition H

def spinKernelSupportStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ),
    fullSpinSupport (boltzmann H)

def spinKernelJoinStatement : Prop :=
  ∀ (V : Type) [DecidableEq V] (B : Finset V),
    Function.Injective (joinFixed B (fun _ => true)) ∧
    Set.range (joinFixed B (fun _ => true)) = pinEvent B

def spinKernelImageStatement : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (μ : Law X) (ν : Law Y) (j : Y → X), Measurable j → Function.Injective j →
    ∀ c : ℝ, (∀ y, μ.toMeasure.real {j y} = c * ν.toMeasure.real {y}) →
    ∀ A : Set X, MeasurableSet A →
      μ.toMeasure.real (Set.range j ∩ A) = c * (ν.map j).toMeasure.real A

def spinKernelCancelStatement : Prop :=
  ∀ (V : Type) [Fintype V] (G P : Law (Spin V)) (B : Finset V),
    0 < G.toMeasure (pinEvent B) →
    (∀ A : Set (Spin V), MeasurableSet A →
      G.toMeasure.real (pinEvent B ∩ A) = G.toMeasure.real (pinEvent B) * P.toMeasure.real A) →
    pinned G B = P

def spinKernelScaleStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ) (B : Finset V),
    let j := joinFixed B (fun _ => true)
    ∀ τ, (boltzmann H).toMeasure.real {j τ} =
      partition (H ∘ j) / partition H * (boltzmann (H ∘ j)).toMeasure.real {τ}

def spinKernelRestrictionStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ) (B : Finset V),
    let j := joinFixed B (fun _ => true)
    ∀ A : Set (Spin V), MeasurableSet A →
      (boltzmann H).toMeasure.real (pinEvent B ∩ A) =
        partition (H ∘ j) / partition H * ((boltzmann (H ∘ j)).map j).toMeasure.real A

def spinKernelPinStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ) (B : Finset V),
    (boltzmann H).toMeasure.real (pinEvent B) =
      partition (H ∘ joinFixed B (fun _ => true)) / partition H ∧
    0 < (boltzmann H).toMeasure (pinEvent B) ∧
    pinned (boltzmann H) B =
      (boltzmann (H ∘ joinFixed B (fun _ => true))).map (joinFixed B (fun _ => true))

def spinKernelFiniteStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ),
    0 < partition H ∧ fullSpinSupport (boltzmann H) ∧
    (∀ σ, (boltzmann H).toMeasure.real {σ} = Real.exp (H σ) / partition H) ∧
    (IsEmpty V → (∀ σ, H σ = 0) → partition H = 1) ∧
    ∀ B : Finset V, 0 < (boltzmann H).toMeasure (pinEvent B) ∧
      pinned (boltzmann H) B =
        (boltzmann (H ∘ joinFixed B (fun _ => true))).map (joinFixed B (fun _ => true))

end Parisi
