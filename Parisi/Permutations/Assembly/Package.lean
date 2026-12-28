module
public import Parisi.Permutations.Assembly.Trace
public import Parisi.Permutations.Assembly.Gibbs
public import Parisi.Permutations.Assembly.Relabel
public import Parisi.Permutations.Assembly.Rate
public import Parisi.Permutations.Assembly.Swap
public import Parisi.Permutations.Assembly.Average
public import Parisi.Permutations.Assembly.Upper
public import Parisi.Packages.Interface

public section
namespace Parisi
open Contracts

theorem permutationsPackage_of_estimates (hu : PermPressureUpperStatement)
    (hs : PermSwapSignStatement) (hw : PermWeightedSignStatement) :
    PermutationsPackageStatement := by
  intro hp hc hg hm p V _ _ K C hN hK hC
  let _ : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le (Nat.zero_lt_succ 1) hN)
  have hsign := hs hc p V K hK
  exact ⟨hu hc hg hm p V K hN hK, hsign, hw hp p V K C hK hC hsign⟩

theorem permutationsPackage_of_leaves
    (hend : PermEndpointStatement) (hfold : PermTraceFoldStatement)
    (hrow : PermTraceRowStatement) (hdiag : PermDiagonalStatement)
    (hthin : PermThinStatement) (habs : PermMeanAbsStatement) (hcost : PermRowCostStatement)
    (htest : PermPairTestStatement) (hmeas : PermPairMeasurableStatement)
    (hreal : PermRealizedStatement) (hspin : PermSpinSumStatement)
    (haction : PermEdgeActionStatement) (henergy : PermEnergyRelabelStatement)
    (hnoise : PermNoiseStatement) (henv : PermLinearEnvelopeStatement)
    (heb : PermEnergyBoundStatement) (hzb : PermPartitionBoundStatement)
    (hcount : PermEdgeCountStatement) (hsel : PermEdgeSelectStatement)
    (hext : PermExteriorSumStatement) (hsupp : PermSwapSupportStatement)
    (hav : PermAverageValidStatement) (horbit : PermAverageOrbitStatement)
    (htotal : PermAverageTotalStatement) (hflat : PermFlatValueStatement)
    (havgB : PermAverageBondsStatement) (hjen : PermJensenStatement)
    (hskrow : PermSKRowStatement) (hcorr : PermCorrectionStatement) :
    PermutationsPackageStatement := by
  have hcore := permTraceCore_of_rows hend hfold hrow
  have htrace := permTraceReduction_of_bounds hcore hdiag hthin habs hcost
  have hint := permPairIntegral_of_tests htest hmeas
  have hq := permPairFacts_of_integral hreal hint
  have hm := permEdgeMoment_of_spinSum hreal hint hspin
  have hZ := permPartitionRelabel_of_energy haction henergy
  have hi := permLogIntegrable_of_envelope henv (permLogBound_of_energy heb hzb)
  have hf := permFreeRelabel_of_partition hZ hnoise hi
  have hdouble := permDoubleCount_of_fibers hcount hsel
  have hr := permOrderedRate_of_doubleCount hdouble permBondFacts hm
  have hs := permSupport_of_concavity permBondFacts
  have hswap := permSwapRate_of_exterior permRelabelValid hr hq hsupp hext
  have hsign := permSwapSign_of_rate permRelabelValid hs hf hswap
  have hw := permWeightedSign_of_trace hq htrace
  have hentry := permAverageEntry_of_orbit hav horbit htotal hflat
  have hmean := permFreeAverage_of_jensen permRelabelValid permBondFacts hf havgB hjen
  have he := permExcess_of_rows hav hentry hq hskrow hcorr
  have hstep := permPressureStep_of_support hs hr
  have hcomp := permPressureComparison_of_average hmean hav permSKValid hstep he
  exact permutationsPackage_of_estimates
    (permPressureUpper_of_comparison hcomp permSKUpper_of_minimum) hsign hw

end Parisi
