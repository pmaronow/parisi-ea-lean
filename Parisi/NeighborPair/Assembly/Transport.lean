module
public import Parisi.NeighborPair.Statements.Transport
public import Parisi.Main.Interface

public section
open Filter
namespace Parisi
open Contracts Main

theorem npSwapPair_of_tests (he : npPairEligibleStatement)
    (hs : SiteSwapStatement) : npSwapPairStatement := by
  intro p
  obtain ⟨C, hC, h⟩ := hs p
  refine ⟨C, hC, h.mono ?_⟩
  intro d hd L s t hst x z c
  obtain ⟨hf, hu⟩ := he d L x z c
  have hmove : Spatial.swapTest s t (npPairTest x z c) =
      npPairTest (Equiv.swap s t x) (Equiv.swap s t z) c := rfl
  have htest := hd L s t hst (npPairTest x z c) hf hu
  rw [hmove] at htest
  exact htest

theorem npTwoSwap_of_move (hm : npGoodMoveStatement) (hs : npSwapPairStatement)
    (hG : GeometryStatement) : npTwoSwapStatement := by
  intro p
  obtain ⟨C, hC, h⟩ := hs p
  refine ⟨C, hC, h.mono ?_⟩
  intro d hd L x z hxz c w hw hgood
  have hN := ((hG d).2.2 L).2.2.2.1
  refine hm _ x z (neighbors x).val (neighbors z).val w
    (fun s t => mixed (finite p d L) s t c) (C / Real.sqrt d.val) hxz hw hgood ?_ ?_
  · exact fun a ha s t => hd L x a ((hN x).2 a |>.mp ha) s t c
  · exact fun b hb s t => hd L z b ((hN z).2 b |>.mp hb) s t c

end Parisi
