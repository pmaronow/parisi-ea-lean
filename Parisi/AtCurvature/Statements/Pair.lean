module
public import Parisi.Cascade.Interface
public import Parisi.Vendor.Spin.SpinGlassOrder.Principal

@[expose] public section
namespace Parisi.AtCurvature
open Contracts

def PublicPairStatement : Prop :=
  FiniteRecursionStatement → ParisiMinimumStatement → ∀ p : Parameters,
    SpinGlass.IsParisiPair p.t p.γ (functional p) (parisiMeasure p)

end Parisi.AtCurvature
