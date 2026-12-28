module
public import Parisi.ParisiConvexity.Statements.Potential
public import Parisi.Cascade.Interface

@[expose] public section
namespace Parisi.ParisiConvexity
open Contracts

def PhiUniqueStatement : Prop :=
  FiniteRecursionStatement → ∀ (p : Parameters) (U : OrderLaw → ℝ → ℝ),
    SpinGlass.IsFixedFieldGridExtension p.t U → phi p = U

def PhiValueStatement : Prop :=
  FiniteRecursionStatement → ∀ p : Parameters, phi p = shiftedPotential p

end Parisi.ParisiConvexity
