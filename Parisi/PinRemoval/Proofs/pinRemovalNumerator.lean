module
public import Parisi.PinRemoval.Statements.Limit

namespace Parisi.PinRemoval.Proofs

open Filter Topology
open Parisi.Spatial

private theorem fullMass_eq_fixed_mul (p : Parameters) (d : Dim) (L : Side)
    (P B : Finset (Torus d L)) (ω : Env d L) (σ : Spin (Torus d L))
    (hb : 0 < extra (amp d L .auxiliary B) ω.2 σ) :
    fullMass p P B ω σ = fixedMass p P ω.1 σ * extra (amp d L .auxiliary B) ω.2 σ := by
  dsimp only [fullMass, allowed, fixedMass, auxSpin]
  split_ifs with h
  · rw [Real.exp_add, Real.exp_log hb]
  · rw [zero_mul]

private theorem marginal_eq_fixed_mul_sum (p : Parameters) (d : Dim) (L : Side)
    (P B : Finset (Torus d L)) (S : Finset (Leaves d)) (ω : Env d L) (σ : Spin (Torus d L)) :
    marginal (cutMass p P B S ω) σ =
      fixedMass p P ω.1 σ *
        ∑ a : ↥(box S), cutWeight S ω.2.1 a * Real.exp (gain B ω.2.2 a.val σ) := by
  dsimp only [marginal, cutMass, tilted, baseMass]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

public theorem pinRemovalNumerator : Parisi.pinRemovalNumeratorStatement := by
  unfold Parisi.pinRemovalNumeratorStatement
  intro p d L P B ω σ b hb hlim
  have hfun : (fun S => marginal (cutMass p P B S ω) σ) =
      fun S => fixedMass p P ω.1 σ *
        ∑ a : ↥(box S), cutWeight S ω.2.1 a * Real.exp (gain B ω.2.2 a.val σ) :=
    funext fun S => marginal_eq_fixed_mul_sum p d L P B S ω σ
  rw [hfun, fullMass_eq_fixed_mul p d L P B ω σ hb]
  exact hlim.const_mul _

end Parisi.PinRemoval.Proofs
