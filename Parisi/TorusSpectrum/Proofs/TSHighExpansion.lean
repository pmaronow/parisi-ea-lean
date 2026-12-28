module
public import Parisi.TorusSpectrum.Statements.Symbols

namespace Parisi.TorusSpectrum.Proofs

open Parisi Parisi.Spatial

public theorem TSHighExpansion : Parisi.TSHighExpansionStatement := by
  intro hK hW d L v x

  have hsum : ∀ y : Torus d L,
      ∑ k ∈ highModes d L, wave k (x - y) = ∑ k ∈ highModes d L, wave k x * wave k (-y) :=
    fun y => Finset.sum_congr rfl fun k _ => (hW d L k).2.2.2.2 x y

  have hA : ((act (high d L) v x : ℝ) : ℂ)
      = ∑ y, (∑ k ∈ highModes d L, wave k x * wave k (-y)) / (Fintype.card (Torus d L) : ℂ) * (v y : ℂ) := by
    unfold act
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.ofReal_mul, hK d L x y, hsum y]
  rw [hA]
  unfold ft
  simp only [Finset.sum_div, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end Parisi.TorusSpectrum.Proofs
