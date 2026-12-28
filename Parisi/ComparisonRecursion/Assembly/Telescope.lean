module
public import Parisi.ComparisonRecursion.Statements.Telescope

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Parisi
open Spatial Contracts

theorem crGeneral_of_increments (hp : CRPinSupportStatement) (hf : CRFreezeStatement)
    (hm : CRMatchStatement) (hb : CRMoveBuildStatement) (hs : CRSwapSitesStatement)
    (ht : CRTelescopeStatement) (hc : CRTotalStatement)
    (hi : CRSwapStatement) : CRGeneralStatement := by
  intro p d L B c A K m n v R h m₀ n₀ W hn hv hstar href
  apply (h.data.base.sup B).2 n v R
  intro F hF
  obtain ⟨Z, G, hu, hz, hzv, hr, hB, he⟩ := hf hp p d L B h.data.base.aux n v R F hF
  rw [he]
  exact (ht hm hb hs h.data.geo p d L B W m₀ n₀ n v R _ hn hv hstar href
    (hi p d L B c A K m n v R h) Z G hu hz hzv hr hB).trans (hc p d L B c A K m n v R h Z W hzv)

theorem crRecursion_of_comparisons (hh : CRCaseStatement) (hp : CRPositiveStatement)
    (ha : CRAdvertiseStatement) (hg : CRGeneralStatement)
    (hf : CRFinishStatement) : CRRecursionStatement := by
  intro p d L c A K h m n v R B hb he
  have t := hh p d L B c A K m n v R h hb he
  have f := hf p d L B (c+1) K
  constructor
  · intro N F r hN
    have hi : pinInput B N F r (A+1) m n v R :=
      ⟨hb, (h.step m _ n v R he).1, hN.2.2⟩
    exact (ha p d L B c K m n v R _ h.base t.num
      (hp p d L c A K h B N F r m n v R hi)).trans
      (f (eta d) m n v R h.base t.num.range.1 h.kpos t.num.etaB.1)
  · intro m₀ n₀ W hn hv _hcap hs hr
    exact (hg p d L B c A K m n v R t m₀ n₀ W hn hv hs hr).trans
      (f 1 m n v R h.base t.num.range.1 h.kpos zero_le_one)

end Parisi
