module
public import Parisi.Local.Profile

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local

def SensEnergyStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (C : Radius) (K K' : Profile V), ValidProfile K → ValidProfile K' →
    (∀ i, row K i ≤ C.val) → (∀ i, row K' i ≤ C.val) →
    |correction p K' - correction p K| ≤
      Real.sqrt (p.t * C.val * amplitudeCost p K K' / (2 * Fintype.card V))

def SensFieldStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K K' : Profile V) (ψ : ℝ → ℝ), (∀ x, ψ (-x) = -ψ x) →
    (∀ x y, |ψ x - ψ y| ≤ 2 * |x-y|) →
    |oddField p K' ψ - oddField p K ψ| ≤
      2 * Real.sqrt (p.γ * amplitudeCost p K K' / Fintype.card V)

def SensSiteStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V), ValidProfile K →
    ∀ ψ : ℝ → ℝ, (∀ x, ψ (-x) = -ψ x) → (∀ x y, |ψ x - ψ y| ≤ 2 * |x-y|) →
      oddField p K ψ = atField p (fun h => ψ h * deriv (barI p K) h)

def SensRowStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V), ValidProfile K →
    |1 - oddField p K id / p.γ -
      mean (fun i => average (profileEnsemble p K) (fun σ => weighted (K i) σ 0 1))| ≤
        Real.sqrt (defect K)

end Parisi
