-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.WIT.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.BP.REMP

open Filter MeasureTheory Set
open scoped BigOperators Classical Topology

def TanhDivArgumentAntitone : Prop :=
  AntitoneOn (fun x : ℝ => Real.tanh x / x) (Ioi 0)

def TanhSquareAverageDivVarianceAntitone : Prop :=
  TanhDivArgumentAntitone →
    AntitoneOn (fun v : ℝ => WIT.tanhSquareAverage v / v) (Ioi 0)

def UnorderedPairOverlapSum : Prop :=
  ∀ (N : ℕ) (u : Fin N → ℝ), (∀ i : Fin N, u i ^ 2 = 1) →
    2 * (∑ e : Bond (Fin N), u e.val.out.1 * u e.val.out.2) =
      (∑ i : Fin N, u i) ^ 2 - (N : ℝ)

def ReplicaSymmetricFixedPoint : Prop :=
  ∀ (t γ : ℝ), 0 < t → 0 < γ →
    ∃! q : ℝ, q ∈ Ioo (0 : ℝ) 1 ∧ q = WIT.tanhSquareAverage (γ + t * q)

def PositiveFieldInstability : Prop :=
  ∀ (t γ : ℝ), 0 < t → 0 < γ → ∀ qRS ∈ Ioo (0 : ℝ) 1,
    qRS = WIT.tanhSquareAverage (γ + t * qRS) →
    1 < t * pointMassStabilityIntegral t γ qRS →
    ∀ (Φ : OrderParameter → ℝ) (μ : OrderParameter),
      IsParisiPair t γ Φ μ → 0 < overlapVariance μ

def LargeBondVariance : Prop :=
  ∀ γ : ℝ, 0 < γ → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
    ∀ (Φ : OrderParameter → ℝ) (μ : OrderParameter),
      IsParisiPair t γ Φ μ → 0 < overlapVariance μ

def ZeroFieldDirac : Prop :=
  ∀ t : ℝ, 0 < t → ∀ (Φ : OrderParameter → ℝ) (μ : OrderParameter),
    IsParisiPair t 0 Φ μ →
      (∀ q : Icc (0 : ℝ) 1,
        Φ (orderDirac q) =
          (∫ z, Real.log (2 * Real.cosh (Real.sqrt (t * (q : ℝ)) * z)) ∂standardNormal) +
            t * (1 - (q : ℝ)) ^ 2 / 4) ∧
      (1 < t → 0 < overlapMoment μ 2)

noncomputable def unorderedSKCovariance (t : ℝ) {N : ℕ} (σ τ : Config (Fin N)) : ℝ :=
  t / ((N : ℝ) - 1) * ∑ e : Bond (Fin N),
    (spin σ e.val.out.1 * spin τ e.val.out.1) *
      (spin σ e.val.out.2 * spin τ e.val.out.2)

def UnorderedSKCovariance : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    (∀ N : ℕ, 2 ≤ N → ∀ σ τ : Config (Fin N),
      unorderedSKCovariance t σ τ =
        t * ((N : ℝ) ^ 2 * windowOverlap Finset.univ σ τ ^ 2 - (N : ℝ)) /
          (2 * ((N : ℝ) - 1))) ∧
    (∀ (σ τ : ∀ N : ℕ, Config (Fin N)) (q : ℝ),
      Tendsto (fun N : ℕ => windowOverlap Finset.univ (σ N) (τ N)) atTop (𝓝 q) →
      Tendsto (fun N : ℕ => unorderedSKCovariance t (σ N) (τ N) / (N : ℝ))
        atTop (𝓝 (t * q ^ 2 / 2)))

def TalagrandConvention : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    (∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β →
      (β ^ 2 / (N : ℝ) = t / ((N : ℝ) - 1) ↔
        β = Real.sqrt (t * (N : ℝ) / ((N : ℝ) - 1)))) ∧
    Tendsto (fun N : ℕ => Real.sqrt (t * (N : ℝ) / ((N : ℝ) - 1)))
      atTop (𝓝 (Real.sqrt t))

def PanchenkoConvention : Prop :=
  ∀ (t γ β₂ β₁ : ℝ), 0 ≤ t → 0 ≤ γ →
    ((∀ q ∈ Icc (-1 : ℝ) 1, t * q ^ 2 / 2 + γ * q = β₂ ^ 2 * q ^ 2 + β₁ ^ 2 * q) ↔
      β₂ ^ 2 = t / 2 ∧ β₁ ^ 2 = γ)

def SKConventions : Prop :=
  UnorderedSKCovariance ∧ TalagrandConvention ∧ PanchenkoConvention

def Target : Prop :=
  ReplicaSymmetricFixedPoint ∧ PositiveFieldInstability ∧ LargeBondVariance ∧
    ZeroFieldDirac ∧ SKConventions

end SpinGlass.BP.REMP
