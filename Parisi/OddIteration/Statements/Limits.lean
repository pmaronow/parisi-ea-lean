module
public import Parisi.OddIteration.Statements.Pinned
public import Parisi.Spatial.Interface

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Contracts Filter

def oiFreeLimitStatement : Prop :=
  LocalChainStatement → AuxKernelStatement →
  ∀ (p : Parameters) (C : ℝ), 0 < C →
    (∀ᶠ d : Dim in atTop, ∀ L : Side, oneStep p C d L) →
    ∀ᶠ d : Dim in atTop, ∀ L : Side, iterTest p (oiFreeExp C) d L

def oiPinLimitStatement : Prop :=
  LocalChainStatement → AuxKernelStatement → PinSeriesStatement →
  ∀ (p : Parameters) (C : ℝ) (A : ℕ), 0 < C → 1 ≤ A →
    (∃ D : ℝ, 0 < D ∧ ∀ᶠ d : Dim in atTop, ∀ L : Side, oneStepPin p C D (A+100) d L) →
    ∃ D' : ℝ, 0 < D' ∧ ∀ᶠ d : Dim in atTop, ∀ L : Side, iterPin p 60 D' A d L

end Parisi
