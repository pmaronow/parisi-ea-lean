module
public import Parisi.Spatial.Interface
public import Parisi.SwapRemainder.Statements.Tail
public import Parisi.SwapRemainder.Statements.Score
public import Parisi.SwapRemainder.Statements.OddTail
public import Parisi.SwapRemainder.Statements.Mask
public import Parisi.SwapRemainder.Statements.PinSum

@[expose] public section
noncomputable section
open Filter
namespace Parisi
open Spatial Contracts

def sRCommon (p : Parameters) (C : ℝ) (d : Dim) (L : Side) (i : System) : Prop :=
  chainFacts d L ∧ sRPathLaw p d L i ∧ sRLinear p d L i ∧
    sRChainTools p d L i ∧ tailFacts p C d L i ∧ oddTail p C d L i

def SRCommonStatement : Prop :=
  ColumnSwapStatement → LocalChainStatement → ExchangeScoreStatement → AuxKernelStatement →
  ReplicasStatement → ∀ p : Parameters, ∃ C : ℝ, 0 < C ∧
    ∀ᶠ d : Dim in atTop, ∀ (L : Side) (i : System), sRCommon p C d L i

def SRPinnedStatement : Prop :=
  PinSeriesStatement → ∀ (p : Parameters) (C : ℝ), 0 < C →
    (∀ᶠ d : Dim in atTop, ∀ (L : Side) (i : System), sRCommon p C d L i) →
    ∀ A : ℕ, 1 ≤ A → ∃ D : ℝ, 0 < D ∧ ∀ᶠ d : Dim in atTop,
      ∀ (L : Side) (i : System), pinnedTail p D A d L i

end Parisi
