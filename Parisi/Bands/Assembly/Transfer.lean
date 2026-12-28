module

public import Parisi.Bands.Statements.Transfer

@[expose] public section
open MeasureTheory Filter Set
namespace Parisi
open Contracts Main

theorem bandsDiagonalMap : BandsDiagonalMapStatement :=
  fun _ => measurable_pi_iff.mpr fun _ => measurable_id

theorem bandsJointTests_of_maps (ht : BandsTupleSpaceStatement)
    (hs : BandsSampleMapsStatement) (hd : BandsDiagonalMapStatement)
    (hm : BandsMapTestStatement) : BandsJointTestsStatement := by
  intro hw hr S _ P k A Q hq
  obtain ⟨hb, hc⟩ := ht hw k
  have H := hm k hb hc
  have hdg := H _ Q (fun G _ => G) (hd k)
  have hsamp := fun d => H _ (P d) (fun G i => conditional (A d i) G)
    (hs hr (S d) k (A d)).2.2
  constructor
  · intro f
    exact (hq f).congr fun d => (hsamp d f).2.2.2.symm
  · intro f
    exact ⟨(hdg f).1, (hdg f).2.1, fun d =>
      ⟨(hsamp d f).2.1, (hsamp d f).2.2.1⟩⟩

theorem bandsCoordinate_of_cylinder (hd : BandsDiagonalMapStatement)
    (hc : BandsCylinderStatement) : BandsCoordinateStatement := by
  intro hw Q O ho hm b hb k R hR i
  have h := hc k i O ho hm
  have he : (diagLaw k Q).toMeasure.real {z | z i ∈ O} = Q.toMeasure.real O :=
    (h.2.2 _ Q (fun G _ => G) (hd k)).2
  exact hw.2.2.2.1 k R (diagLaw k Q) hR _ h.1 b (he.symm ▸ hb)

theorem bandsTransfer_of_coordinate (hj : BandsJointTestsStatement)
    (hc : BandsCylinderStatement) (hs : BandsSampleMapsStatement)
    (hb : BandsCoordinateStatement) : BandsTransferStatement := by
  intro hw hr Q O ho hm b hlt S _ P k A hq i
  have h := hb hw Q O ho hm b hlt k (fun d => conditionalJoint (A d) (P d))
    (hj hw hr S P k A Q hq).1 i
  have hp := fun d => (hc k i O ho hm).2.2 _ (P d) (fun G j => conditional (A d j) G)
    (hs hr (S d) k (A d)).2.2
  exact ⟨fun d => (hp d).1, h.mono fun d hd => hd.trans_eq (hp d).2⟩

theorem bandsTransfer_of_maps (ht : BandsTupleSpaceStatement)
    (hs : BandsSampleMapsStatement) (hm : BandsMapTestStatement)
    (hc : BandsCylinderStatement) : BandsTransferStatement :=
  bandsTransfer_of_coordinate (bandsJointTests_of_maps ht hs bandsDiagonalMap hm) hc hs
    (bandsCoordinate_of_cylinder bandsDiagonalMap hc)

end Parisi
