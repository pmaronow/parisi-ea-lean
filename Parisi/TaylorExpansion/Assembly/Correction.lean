module
public import Parisi.TaylorExpansion.Statements.Correction

public section
namespace Parisi
open Spatial Contracts

theorem tayCSingle_of_geometry_and_interaction
    (geometry : TayCGeometryStatement)
    (iRep : TayCInteractionRepStatement) (iErr : TayCInteractionErrorStatement)
    (pRep : TayCPartRepStatement) (pErr : TayCPartErrorStatement) :
    TayCSingleStatement := by
  intro geom d L chain forms N A m n v R b s B F pin C P poly h hh
  obtain ⟨hm, _, _, _, hb, hs, _⟩ := pin.1
  obtain ⟨hr, hu, hw⟩ := geometry geom d L B b s R pin.2.1 hb hs h hh
  exact ⟨pRep d L forms m n v R C P b s h hm poly hr hu hw _ _
           (iRep d L chain forms N A m n v R b s B F pin h hr),
         pErr d L forms m n R C P b s h poly _ _ _ _
           (iErr d L chain forms N A m n v R b s B F pin h)⟩

theorem tayCCollect_of_sums
    (rep : TayCSumRepStatement) (err : TayCSumErrorStatement) :
    TayCCollectStatement := by
  intro d L forms n v R a t e q D f g he hq hs
  obtain ⟨U, hvalid, hwidth, hmass, hvalue⟩ :=
    rep d L forms n v R a t D g (fun h hh => (hs h hh).1)
  refine ⟨U, hvalid, hwidth, hmass.trans hq, ?_⟩
  rw [hvalue]
  exact fun σ x => (err d L (a*t) e D f g (fun h hh => (hs h hh).2) σ x).trans
    (mul_le_mul_of_nonneg_right hq he)

theorem tayCorrection_of_offsets
    (single : TayCSingleStatement) (collect : TayCCollectStatement)
    (reindex : TayCReindexStatement) (card : TayCCardStatement) (cost : TayCCostStatement) :
    TayCorrectionStatement := by
  intro geom d L chain forms N A m n v R b s B F pin C P hC poly
  obtain ⟨hm, hn, _, _, _, _, _, _, hj, _⟩ := pin.1
  have hcost := cost m n (len N.chain) (tayCOffsets B b s).card B.card C hm hn hj
    (card d L B b s) hC
  obtain ⟨U, hvalid, hwidth, hmass, herror⟩ :=
    collect d L forms (n+4*m) (v+4*m) (8*R+4*m+3) (2^(len N.chain))
      (2 + wordCost C n m) (Real.sqrt (rho d L)) (B.card * wordCost (8*C) n m)
      (tayCOffsets B b s)
      (fun h => tayCPart P b s h (tayCInteraction N F h false))
      (fun h => tayCPart P b s h (tayCInteraction N F h true))
      (Real.sqrt_nonneg _) hcost (single geom d L chain forms N A m n v R b s B F pin C P poly)
  refine ⟨U, hvalid, hwidth, hmass, ?_⟩
  intro σ x
  rw [reindex d L B N F P b s σ x]
  exact herror σ x

theorem tayCorrection_of_leaves
    (reindex : TayCReindexStatement) (card : TayCCardStatement) (geometry : TayCGeometryStatement)
    (iRep : TayCInteractionRepStatement) (iErr : TayCInteractionErrorStatement)
    (pRep : TayCPartRepStatement) (pErr : TayCPartErrorStatement)
    (sumRep : TayCSumRepStatement) (sumErr : TayCSumErrorStatement)
    (cost : TayCCostStatement) : TayCorrectionStatement :=
  tayCorrection_of_offsets
    (tayCSingle_of_geometry_and_interaction geometry iRep iErr pRep pErr)
    (tayCCollect_of_sums sumRep sumErr) reindex card cost

end Parisi
