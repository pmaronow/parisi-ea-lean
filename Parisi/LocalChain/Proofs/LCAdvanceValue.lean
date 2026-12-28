module
public import Parisi.LocalChain.Statements.Offset

namespace Parisi.LocalChain.Proofs
open Parisi.Spatial

set_option maxHeartbeats 200000 in
public theorem LCAdvanceValue : Parisi.LCAdvanceValueStatement := by
  intro hWS hMove hConv d L s b W G A hG σ x

  have hval : (Parisi.lcAdvance s b W G).value σ x
      = ∑ t, convolve s true 0 t * A σ (x + t) (x + b) := by
    show (Parisi.lcWeighted W (convolve s true 0)
        (fun t => Parisi.lcShift t (G (b - t)))).value σ x = _
    rw [(hWS W (convolve s true 0) (fun t => Parisi.lcShift t (G (b - t)))).2 σ x]
    refine Finset.sum_congr rfl fun t _ => ?_
    show convolve s true 0 t * (Parisi.lcShift t (G (b - t))).value σ x = _
    rw [(hMove (G (b - t)) t t σ x).1, hG (b - t) σ (x + t)]
    rw [show x + t + (b - t) = x + b by abel]

  have hT : ∀ t, convolve s true x (x + t) = convolve s true 0 t := by
    intro t
    have h := (hConv s true (fun h => by cases h)).2.1 0 t x
    rw [zero_add, add_comm t x] at h
    exact h

  have hreidx : ∑ t, convolve s true x (x + t) * A σ (x + t) (x + b)
      = ∑ z, convolve s true x z * A σ z (x + b) :=
    Equiv.sum_comp (Equiv.addLeft x) (fun z => convolve s true x z * A σ z (x + b))
  rw [hval]
  show ∑ t, convolve s true 0 t * A σ (x + t) (x + b)
      = ∑ z, convolve s true x z * A σ z (x + b)
  rw [← hreidx]
  exact Finset.sum_congr rfl fun t _ => by rw [hT t]

end Parisi.LocalChain.Proofs

public theorem Parisi.LCAdvanceValue : Parisi.LCAdvanceValueStatement :=
  Parisi.LocalChain.Proofs.LCAdvanceValue
