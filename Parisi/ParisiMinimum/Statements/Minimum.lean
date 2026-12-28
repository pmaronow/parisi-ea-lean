module
public import Parisi.ParisiMinimum.Statements.Pair

@[expose] public section
namespace Parisi.ParisiMinimum
open Contracts

def GridConstructionStatement : Prop :=
  FiniteRecursionStatement → ∀ p : Parameters,
    SpinGlass.ScalarGridConstruction p.t (phi p)

def GridResultsStatement : Prop :=
  FiniteRecursionStatement → ∀ p : Parameters,
    SpinGlass.ScalarGridResults p.t (phi p)

def PairFromGridStatement : Prop :=
  ∀ p : Parameters, SpinGlass.ScalarGridResults p.t (phi p) →
    ∃ (F : OrderLaw → ℝ) (μ : OrderLaw), SpinGlass.IsParisiPair p.t p.γ F μ

def PublicPairExistsStatement : Prop :=
  FiniteRecursionStatement → ∀ p : Parameters,
    ∃ μ : OrderLaw, SpinGlass.IsParisiPair p.t p.γ (functional p) μ

def UniqueMinimumStatement : Prop :=
  FiniteRecursionStatement → ∀ p : Parameters, ∃! μ : OrderLaw, Minimizes p μ

end Parisi.ParisiMinimum
