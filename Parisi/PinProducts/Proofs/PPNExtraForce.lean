module
public import Parisi.PinProducts.Statements.Numerator

namespace Parisi.PinProducts.Proofs

open Parisi Parisi.Spatial
open scoped Classical

private theorem twist_amp_force {d : Dim} {L : Side} (i : System) (B A : Finset (Torus d L))
    (y : Vec d L) (σ : Spin (Torus d L)) :
    twist (amp d L i B) y (PP.force B A σ) = twist (amp d L i B) y σ := by
  unfold twist
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ B
  · simp [amp, hx]
  · simp [PP.force, hx]

public theorem PPNExtraForce : Parisi.PPNExtraForceStatement := by
  unfold Parisi.PPNExtraForceStatement
  intro i d L B A τ σ
  simp only [extra, twist_amp_force]

end Parisi.PinProducts.Proofs
