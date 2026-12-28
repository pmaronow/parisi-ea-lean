module
public import Parisi.AtomicApproximation.Statements.Grids

namespace Parisi.AtomicApproximation.Proofs

public theorem OrderedCarrier : Parisi.AtomicApproximation.OrderedCarrierStatement := by
  intro s hs
  have hpos : 0 < s.card := Finset.card_pos.mpr hs
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
  have h : s.card = r + 1 := hr
  refine ⟨r, s.orderEmbOfFin h, h, ?_, ?_⟩
  · exact (s.orderEmbOfFin h).strictMono
  · exact Finset.range_orderEmbOfFin s h

end Parisi.AtomicApproximation.Proofs
