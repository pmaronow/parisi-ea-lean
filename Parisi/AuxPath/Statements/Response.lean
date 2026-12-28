module
public import Parisi.AuxPath.Statements.IPOutput
public import Parisi.Spatial.Interface
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Spatial

namespace AuxPath
def pairDen (m t : ℝ) : ℝ := (1+m) * Real.exp t + (1-m) * Real.exp (-t)

def pairSlope (m t : ℝ) : ℝ :=
  ((1+m) * Real.exp t - (1-m) * Real.exp (-t)) / pairDen m t

def pairMean {V : Type} (x y : V) (G : Law (Spin V)) : ℝ :=
  ∫ σ, sign (σ x) * sign (σ y) ∂G.toMeasure

variable {d : Dim} {L : Side}

def pairKernel (p : Parameters) (d : Dim) (L : Side) : Env d L → Law (Spin (Torus d L)) :=
  (auxSpin p (torusK d L) (fun _ => 1)).conditionPlus ∅

def pairLog (H : Spin (Torus d L) → ℝ) (x y : Torus d L) (t : ℝ) (τ : Tree d L) : ℝ :=
  Real.log (∫ α, partition (fun σ =>
    H σ + t * (sign (σ x) * sign (σ y)) + twist (fun _ => 1) (leafField τ α) σ)
    ∂τ.1.toMeasure)

def pairRoot (H : Spin (Torus d L) → ℝ) (x y : Torus d L) (t : ℝ) : ℝ :=
  backward (fun σ => H σ + t * (sign (σ x) * sign (σ y))) 1 (depth d) 0
end AuxPath
open AuxPath

def auxPathRespWeightStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ) (σ : Spin V),
    (pinned (boltzmann H) ∅).toMeasure.real {σ} = Real.exp (H σ) / partition H

def auxPathRespMeanStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (x y : V),
    Measurable (pairMean x y) ∧ ∀ G : Law (Spin V),
      Integrable (fun σ => sign (σ x) * sign (σ y)) G.toMeasure ∧ |pairMean x y G| ≤ 1

def auxPathRespSplitStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ) (x y : V)
    (G : Law (Spin V)),
    (∀ σ, G.toMeasure.real {σ} = Real.exp (H σ) / partition H) →
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ,
      partition (fun σ => H σ + t * (sign (σ x) * sign (σ y))) =
        c * pairDen (pairMean x y G) t

def auxPathRespCollapseStatement : Prop :=
  ∀ (d : Dim) (L : Side) (τ : Tree d L),
    (∀ σ, Integrable (fun α => Real.exp (twist (fun _ => 1) (leafField τ α) σ))
      τ.1.toMeasure ∧ 0 < extra (fun _ => 1) τ σ) →
    ∀ (H : Spin (Torus d L) → ℝ) (x y : Torus d L) (t : ℝ),
      pairLog H x y t τ = Real.log (partition (fun σ =>
        (H σ + Real.log (extra (fun _ => 1) τ σ)) + t * (sign (σ x) * sign (σ y))))

def auxPathRespRatioStatement : Prop :=
  ∀ m : ℝ, |m| ≤ 1 → pairSlope m 0 = m ∧
    ∀ t : ℝ, 0 < pairDen m t ∧ |pairSlope m t| ≤ 1 ∧ |1 - pairSlope m t ^ 2| ≤ 1

def auxPathRespDerivStatement : Prop :=
  auxPathRespRatioStatement →
  ∀ m : ℝ, |m| ≤ 1 → ∀ t : ℝ,
    (∀ c : ℝ, 0 < c →
      HasDerivAt (fun r => Real.log (c * pairDen m r)) (pairSlope m t) t) ∧
    HasDerivAt (pairSlope m) (1 - pairSlope m t ^ 2) t

def auxPathRespDomStatement : Prop :=
  auxPathRespRatioStatement → auxPathRespDerivStatement →
  ∀ (A : Type) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (M : A → ℝ) (f : ℝ → A → ℝ),
    Measurable M → (∀ a, |M a| ≤ 1) → (∀ t, Integrable (f t) μ) →
    (∀ᵐ a ∂μ, ∃ c : ℝ, 0 < c ∧ ∀ t, f t a = Real.log (c * pairDen (M a) t)) →
    deriv (deriv (fun t => ∫ a, f t a ∂μ)) 0 = 1 - ∫ a, M a ^ 2 ∂μ

def auxPathRespReplicaStatement : Prop :=
  Contracts.ReplicasStatement → ∀ (V : Type) [Fintype V] [DecidableEq V]
    (x y : V) (G : Law (Spin V)),
    Integrable (fun σ => sign (σ x) * sign (σ y)) G.toMeasure →
    Integrable (fun σ => u σ 0 1 x * u σ 0 1 y) (replicas G).toMeasure ∧
    (∫ σ, u σ 0 1 x * u σ 0 1 y ∂(replicas G).toMeasure) = pairMean x y G ^ 2

def auxPathRespFubiniStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (x y : Torus d L)
    (M : Env d L → ℝ) (J : Noise (Torus d L) → ℝ),
    Measurable M → (∀ e, |M e| ≤ 1) →
    (∀ e, (∫ σ, u σ 0 1 x * u σ 0 1 y ∂(replicas (pairKernel p d L e)).toMeasure) =
      M e ^ 2) →
    (∀ ω, J ω = 1 - ∫ τ, M (ω,τ) ^ 2 ∂treeLaw d L) →
    Integrable J (iid (Features (Torus d L))).toMeasure ∧
    expect p .auxiliary ∅ (fun σ => u σ 0 1 x * u σ 0 1 y) =
      ∫ ω, 1 - J ω ∂(iid (Features (Torus d L))).toMeasure

def auxPathResponseStatement : Prop :=
  Contracts.AuxKernelStatement → Contracts.ReplicasStatement → auxPathIPLogStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (x y : Torus d L),
    let J := fun ω : Noise (Torus d L) => deriv (deriv (fun h : ℝ =>
      backward (fun σ => profileEnergy p (torusK d L) ω σ +
        h * (sign (σ x) * sign (σ y))) 1 (depth d) 0)) 0
    Integrable J (iid (Features (Torus d L))).toMeasure ∧
    expect p .auxiliary ∅ (fun σ => u σ 0 1 x * u σ 0 1 y) =
      ∫ ω, 1 - J ω ∂(iid (Features (Torus d L))).toMeasure

end Parisi
