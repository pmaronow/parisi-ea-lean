module
public import Parisi.ShiftedFields.Assembly.Pair
public import Parisi.ShiftedFields.Assembly.Scalar
public import Parisi.ShiftedFields.Assembly.Product
public import Parisi.ShiftedFields.Assembly.Variation
public import Parisi.Packages.Interface

public section
namespace Parisi
open Contracts

theorem sfEntropy_of_leaves (ratio : sfDensityRatioStatement) (formula : sfLogRatioStatement)
    (square : sfGaussianSquareStatement) (integrate : sfIntegrateQuadStatement)
    (logBound : sfLogBoundStatement) (transport : sfKLEquivStatement)
    (binary : sfKLBinaryStatement) : sfEntropyStatement := by
  have scalar := sfScalarKL_of_likelihood (sfLikelihood_of_density ratio formula square integrate)
  have product := sfProductKL_of_steps (sfKLReindex_of_equiv transport)
    (sfKLStep_of_binary transport binary)
  exact sfEntropy_of_sum (sfEntropySum_of_product product scalar) (sfUnitBound_of_log logBound)

theorem sfComparison_of_entropy (entropy : sfEntropyStatement) (scaleLaw : sfScaleLawStatement)
    (mass : sfGapMassStatement) (diff : sfDifferenceStatement) (bound : sfAbsMeanStatement)
    (pinsker : sfPinskerStatement) (root : sfHalfRootStatement)
    (normalize : sfNormalizeStatement) : sfComparisonStatement :=
  sfComparison_of_tv (sfScaledMean_of_map scaleLaw) (sfTVBound_of_gap mass diff bound)
    (sfFieldTV_of_entropy pinsker root entropy) normalize

theorem sfPackage_of_pair_comparison (pair : sfPairLawStatement)
    (compareMeans : sfComparisonStatement) : ShiftedFieldsPackageStatement := by
  intro G I _ γ v hγ hv
  exact ⟨(pair G I γ v hγ hv).2.2, compareMeans I γ v hγ hv⟩

theorem shiftedFieldsPackage_of_leaves
    (evalRow : sfRowEvalStatement) (site : sfSiteGramStatement) (splitLaw : sfSplitLawStatement)
    (ratio : sfDensityRatioStatement) (formula : sfLogRatioStatement)
    (square : sfGaussianSquareStatement) (integrate : sfIntegrateQuadStatement)
    (logBound : sfLogBoundStatement) (scaleLaw : sfScaleLawStatement)
    (transport : sfKLEquivStatement) (binary : sfKLBinaryStatement)
    (mass : sfGapMassStatement) (diff : sfDifferenceStatement) (bound : sfAbsMeanStatement)
    (pinsker : sfPinskerStatement) (root : sfHalfRootStatement) (normalize : sfNormalizeStatement) :
    ShiftedFieldsPackageStatement :=
  sfPackage_of_pair_comparison (sfPairLaw_of_leaves evalRow site splitLaw)
    (sfComparison_of_entropy (sfEntropy_of_leaves ratio formula square integrate logBound
      transport binary) scaleLaw mass diff bound pinsker root normalize)

end Parisi
