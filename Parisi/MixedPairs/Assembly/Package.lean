module
public import Parisi.MixedPairs.Assembly.Range
public import Parisi.MixedPairs.Assembly.Replacement
public import Parisi.MixedPairs.Assembly.Conclusion
public import Parisi.Packages.Interface

@[expose] public section
namespace Parisi
open Contracts

theorem mixedPairsPackage_of_leaves
    (hcancel : MixedPairsScaleCancelStatement)
    (hη : MixedPairsEtaStatement)
    (hcost : MixedPairsCostLimitStatement)
    (hb : MixedPairsBoundedIntegralStatement)
    (hj : MixedPairsSquareIntegralStatement)
    (he : MixedPairsEntryStatement)
    (hprod : MixedPairsProductsStatement)
    (hblock : MixedPairsBlockStatement) : MixedPairsPackageStatement := by
  intro hn hc hs _ht hr
  have hrange := mixedPairsRange_of_coherence hc hs hcancel
  have hdecay := mixedPairsDecay_of_scales hs hη hcost
  have hreplace := mixedPairsReplacement_of_integrals hr hb hj he hprod
  have hquant := mixedPairsQuantitative_of_replacement hn hrange hreplace
  have hclose := mixedPairsClose_of_quantitative hquant hdecay
  have hm := mixedPairsMoment_of_entries he hprod hb
  have hcenters := mixedPairsCenters_of_one hm (mixedPairsOneCenter_of_block hblock)
  exact mixedPairs_of_centers hclose hcenters

end Parisi
