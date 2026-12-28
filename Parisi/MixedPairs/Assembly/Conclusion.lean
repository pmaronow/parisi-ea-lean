module
public import Parisi.MixedPairs.Statements.Conclusion
public import Parisi.MixedPairs.Statements.Range
public import Parisi.MixedPairs.Statements.Replacement
public import Parisi.Main.Interface

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Parisi
open Contracts Main Spatial

theorem mixedPairsQuantitative_of_replacement (hn : NeighborPairStatement)
    (hrange : MixedPairsRangeStatement) (hr : MixedPairsReplacementStatement) :
    MixedPairsQuantitativeStatement := by
  intro p
  obtain ⟨C, hC, hsites⟩ := hn p
  refine ⟨C, hC, ?_⟩
  intro a ha
  refine (hsites.and (hrange p a ha)).mono ?_
  intro d hd L x y hnear c
  have hxy : x ≠ y := by
    intro h
    subst y
    have hzero : torusDist x x = 0 := by simp [torusDist]
    exact Nat.not_succ_le_zero 0 (hnear.1.trans hzero.le)
  have hij : c.labels.1 ≠ c.labels.2 := by cases c <;> simp [Pattern.labels]
  have hsq := hd.2 L x y hnear.2 _ _ hij
  have hmove := (hr p d L x y c).trans (Real.sqrt_le_sqrt hsq)
  exact (abs_sub_le _ (neighborMixed p x y c) _).trans
    (add_le_add (hd.1 L x y hxy c) hmove)

theorem mixedPairsClose_of_quantitative (hq : MixedPairsQuantitativeStatement)
    (hlim : MixedPairsDecayStatement) : MixedPairsCloseStatement := by
  intro p a ha ε hε
  obtain ⟨C, _, hC⟩ := hq p
  refine ((hC a ha).and ((hlim C).eventually (gt_mem_nhds hε))).mono ?_
  intro d hd L x y hnear c
  exact (hd.1 L x y hnear c).trans hd.2.le

theorem mixedPairsMoment_of_entries (hentry : MixedPairsEntryStatement)
    (hprod : MixedPairsProductsStatement) (hb : MixedPairsBoundedIntegralStatement) :
    MixedPairsMomentStatement := by
  intro Λ c
  have he := hentry Arr id continuous_id
  have h : mixedPairsBounded 1 (pairTest Subtype.val c) :=
    (hprod Arr _ _ (he 0 1) (he c.labels.1 c.labels.2)).1
  exact ⟨h.1, (hb Arr Λ.toMeasure 1 _ h).1⟩

theorem mixedPairsOneCenter_of_block (hb : MixedPairsBlockStatement) :
    MixedPairsOneCenterStatement := by
  intro p Λ hl c ε hε
  obtain ⟨f, hf⟩ := hb c
  refine (hl 4 f ε hε).mono ?_
  intro d hd L x
  have h := hd L x
  simp only [hf] at h
  exact h

theorem mixedPairsCenters_of_one (hm : MixedPairsMomentStatement)
    (hone : MixedPairsOneCenterStatement) : MixedPairsCentersStatement := by
  intro p Λ hl
  refine ⟨hm Λ, ?_⟩
  intro ε hε
  have h (c : Pattern) := hone p Λ hl c ε hε
  refine ((h .same).and ((h .share).and (h .separate))).mono ?_
  intro d hd L x c
  cases c with
  | same => exact hd.1 L x
  | share => exact hd.2.1 L x
  | separate => exact hd.2.2 L x

theorem mixedPairs_of_centers (hclose : MixedPairsCloseStatement)
    (hcenters : MixedPairsCentersStatement) : MixedPairsStatement := by
  intro p
  refine ⟨hclose p, ?_⟩
  intro Λ hl a ha ε hε
  have he := half_pos hε
  refine ((hclose p a ha _ he).and ((hcenters p Λ hl).2 _ he)).mono ?_
  intro d hd L x y hnear c
  exact (abs_sub_le _ (neighborMixed p x x c) _).trans
    ((add_le_add (hd.1 L x y hnear c) (hd.2 L x c)).trans_eq (add_halves ε))

end Parisi
