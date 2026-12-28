module
public import Parisi.Profile.Statements.Arrays

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local Contracts

def profileOnePairStatement : Prop :=
  ∀ (V : Type) [Fintype V] (G : Law (Spin V)) (a : ℕ) (i j : V),
    Integrable (fun σ => sign (σ a i) * sign (σ a j)) (replicas G).toMeasure ∧
    (∫ σ, sign (σ a i) * sign (σ a j) ∂(replicas G).toMeasure) = twoPoint G i j

def profileFixedPairStatement : Prop :=
  ∀ (V : Type) [Fintype V] (G : Law (Spin V)) (i j : V),
    (∫ σ, u σ 0 1 i * u σ 0 1 j ∂(replicas G).toMeasure) = twoPoint G i j ^ 2

def profilePairAverageStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (i j : V),
    average (profileEnsemble p K) (fun σ => u σ 0 1 i * u σ 0 1 j) = pairQ p K i j

def profileWeightedContinuousStatement : Prop :=
  ∀ (V : Type) [Fintype V] (w : V → ℝ) (i : V),
    Continuous (fun σ : ℕ → Spin V => u σ 0 1 i) ∧
    Continuous (fun σ => weighted w σ 0 1)

def profileExpandAverageStatement : Prop :=
  ∀ (V : Type) [Fintype V] (P : Ensemble V) (w : V → ℝ) (F : (ℕ → Spin V) → ℝ),
    Continuous F → (∀ i : V, Continuous (fun σ : ℕ → Spin V => u σ 0 1 i)) →
    (∀ H : (ℕ → Spin V) → ℝ, Continuous H →
      Integrable H (profileSample P) ∧ (∫ σ, H σ ∂profileSample P) = average P H) →
    average P (fun σ => F σ * weighted w σ 0 1) =
      ∑ j, w j * average P (fun σ => F σ * u σ 0 1 j)

def profileMixedTraceStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V]
    (K : Profile V) (i j : V),
    average (profileEnsemble p K) (fun σ => u σ 0 1 j * weighted (K i) σ 0 1) =
      ∑ k, K i k * pairQ p K j k

def profileQuadraticTraceStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V]
    (K : Profile V) (i : V),
    average (profileEnsemble p K) (fun σ => weighted (K i) σ 0 1 ^ 2) =
      ∑ j, ∑ k, K i j * K i k * pairQ p K j k

def profileSecondLawStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V]
    (K : Profile V) (i : V) (C : Radius), ValidProfile K → row K i ≤ C.val →
    secondTest C (fullLaw p C K i) =
      average (profileEnsemble p K) (fun σ => weighted (K i) σ 0 1 ^ 2)

def profileTracesStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V) (C : Radius), ValidProfile K → (∀ i, row K i ≤ C.val) →
    first p K = mean (fun i => ∑ j, K i j * pairQ p K i j) ∧
    second p K = mean (fun i => ∑ j, ∑ k, K i j * K i k * pairQ p K j k) ∧
    second p K = mean (fun i => secondTest C (fullLaw p C K i))

end Parisi
