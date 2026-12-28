module
public import Parisi.SiteSwap.Statements.Sampling
public import Parisi.Spatial.Interface

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi
open Spatial Contracts

def siteSwapPathScoreStatement : Prop :=
  ReplicasStatement → ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    ∀ (x s : Torus d L) (F : Test d L), First 4 F → UnitTest F →
    ∀ θ : ℝ, |along p .original ∅ x s (fun σ => F σ * score 4 x s σ) θ| ≤
      64 * along p .original ∅ x s (siteSwapAbsRow x s 0 1) θ

def siteSwapDerivativeStatement : Prop :=
  ReplicasStatement → ∀ (p : Parameters) (C : ℝ) (d : Dim) (L : Side),
    auxFacts p d L → scoreFacts p C d L →
    ∀ (x s : Torus d L), s ≠ 0 → ∀ F : Test d L, First 4 F → UnitTest F →
    ∀ θ ∈ Icc (0 : ℝ) 1,
      |p.t * along p .original ∅ x s (fun σ => F σ * score 4 x s σ) θ| ≤
        p.t * (64 * C) * expect p .original ∅ (siteSwapAbsRow x s 0 1)

def siteSwapSegmentStatement : Prop :=
  ReplicasStatement → ∀ (p : Parameters) (C : ℝ) (d : Dim) (L : Side),
    auxFacts p d L → scoreFacts p C d L →
    ∀ (x s : Torus d L), s ≠ 0 → ∀ F : Test d L, First 4 F → UnitTest F →
      |expect p .original ∅ F - expect p .original ∅ (swapTest x (x+s) F)| ≤
        p.t * (64 * C) * expect p .original ∅ (siteSwapAbsRow x s 0 1)

def siteSwapPublicStatement : Prop :=
  ExchangeScoreStatement → ReplicasStatement →
    ∀ (p : Parameters) (d : Dim) (L : Side) (n : ℕ) (F : Test d L), First n F →
      (∀ G : Law (Spin (Torus d L)), Integrable F (replicas G).toMeasure) ∧
      Measurable (fun G : Law (Spin (Torus d L)) => ∫ σ, F σ ∂(replicas G).toMeasure) ∧
      Integrable (fun G => ∫ σ, F σ ∂(replicas G).toMeasure) (finite p d L).toMeasure ∧
      expect p .original ∅ F = average (finite p d L) F

def siteSwapExchangeStatement : Prop :=
  ExchangeScoreStatement → AuxKernelStatement → ReplicasStatement →
    ∀ p : Parameters, ∃ A : ℝ, 0 < A ∧ ∀ (d : Dim) (L : Side) (x s : Torus d L),
      s ≠ 0 → ∀ F : Test d L, First 4 F → UnitTest F →
      |average (finite p d L) F - average (finite p d L) (swapTest x (x+s) F)| ≤
        A * expect p .original ∅ (siteSwapAbsRow x s 0 1)

end Parisi
