module
public import Parisi.Packages.Interface
public import Parisi.Branch.Assembly.Product
public import Parisi.Branch.Assembly.Site
public import Parisi.Branch.Assembly.Link
public import Parisi.Branch.Assembly.Moment
public import Parisi.Branch.Assembly.Field
public import Parisi.Branch.Assembly.Split
public import Parisi.Branch.Assembly.Density
public import Parisi.Branch.Assembly.Flip
public import Parisi.Branch.Assembly.Shift
public import Parisi.Branch.Assembly.Limit

public section
namespace Parisi
open Contracts

theorem branchPackage_of_leaves
    (hProduct : BranchProductStatement)
    (hMarginal : BranchMarginalStatement)
    (hTail : BranchTailStatement)
    (hTotal : BranchTotalStatement)
    (hCross : BranchCrossStatement)
    (hInverse : BranchInverseStatement)
    (hNegative : BranchNegativeStatement)
    (hSigned : BranchSignedStatement)
    (hAbsolute : BranchAbsoluteStatement)
    (hTransfer : BranchTransferStatement)
    (hWeight : BranchWeightStatement)
    (hCube : BranchCubeStatement)
    (hOverlap : BranchOverlapStatement)
    (hCenter : BranchCenterStatement)
    (hBound : BranchBoundStatement)
    (hAtoms : BranchAtomsStatement)
    (hPrefix : BranchPrefixStatement)
    (hSnoc : BranchSnocStatement)
    (hFreshValue : BranchFreshValueStatement)
    (hFreshNorm : BranchFreshNormStatement)
    (hLocality : BranchLocalityStatement)
    (hTermCylinder : BranchTermCylinderStatement)
    (hIndices : BranchIndicesStatement)
    (hTermValue : BranchTermValueStatement)
    (hReciprocal : BranchReciprocalStatement)
    (hSquares : BranchSquaresStatement)
    (hRatio : BranchRatioStatement)
    (hMajor : BranchMajorStatement)
    (hVariance : BranchVarianceStatement)
    (hLinearMoment : BranchLinearMomentStatement)
    (hMixture : BranchMixtureStatement)
    (hSection : BranchSectionStatement)
    (hOuter : BranchOuterStatement)
    (hMeasured : BranchMeasuredStatement)
    (hCoeffMeas : BranchCoeffMeasStatement)
    (hNormMeas : BranchNormMeasStatement)
    (hSizes : BranchSizesStatement)
    (hFieldMoments : BranchFieldMomentsStatement)
    (hQMeas : BranchQMeasStatement)
    (hFieldSections : BranchFieldSectionsStatement)
    (hScalarError : BranchScalarErrorStatement)
    (hScaleError : BranchScaleErrorStatement)
    (hIterLinear : BranchIterLinearStatement)
    (hIterBound : BranchIterBoundStatement)
    (hConstants : BranchConstantsStatement)
    (hEdge : BranchEdgeStatement)
    (hIndex : BranchIndexStatement)
    (hReindex : BranchReindexStatement)
    (hBlocks : BranchBlocksStatement)
    (hScale : BranchScaleStatement)
    (hSplitIntegral : BranchSplitIntegralStatement)
    (hWeightsOnEdge : BranchWeightsOnEdgeStatement)
    (hEnergySum : BranchEnergySumStatement)
    (hExtension : BranchExtensionStatement)
    (hAgree : BranchAgreeStatement)
    (hUnnormalized : BranchUnnormalizedStatement)
    (hPartition : BranchPartitionStatement)
    (hSingleRatio : BranchSingleRatioStatement)
    (hLift : BranchLiftStatement)
    (hGate : BranchGateStatement)
    (hFiber : BranchFiberStatement)
    (hFiberMass : BranchFiberMassStatement)
    (hFlipLaw : BranchFlipLawStatement)
    (hFlipSigns : BranchFlipSignsStatement)
    (hFlipTest : BranchFlipTestStatement)
    (hPositive : BranchPositiveStatement)
    (hTestCylinder : BranchTestCylinderStatement)
    (hRelabel : BranchRelabelStatement)
    (hPiece : BranchPieceStatement)
    (hDouble : BranchDoubleStatement)
    (hCap : BranchCapStatement)
    (hCapLip : BranchCapLipStatement)
    (hPhase : BranchPhaseStatement)
    (hWave : BranchWaveStatement)
    (hLikelihood : BranchLikelihoodStatement)
    (hSquare : BranchSquareStatement)
    (hTranslation : BranchTranslationStatement)
    (hCapError : BranchCapErrorStatement)
    (hArgument : BranchArgumentStatement)
    (hIterDiff : BranchIterDiffStatement)
    (hFactorLimit : BranchFactorLimitStatement)
    (hMeanCap : BranchMeanCapStatement)
    (hSize : BranchSizeStatement)
    (hRemove : BranchRemoveStatement)
    (hTriangle : BranchTriangleStatement)
    (hAverage : BranchAverageStatement)
    (hConstant : BranchConstantStatement)
    (hLinear : BranchLinearStatement) : BranchPackageStatement := by
  intro hFactor hSpinKernel hReplicas hGaussian _hProfile hGauge

  have hFacts := branchFacts_of_product hProduct hMarginal hTail hTotal
  have hPoint := branchPoint_of_bounds hCross hInverse hNegative
  have hRemainder := branchRemainder_of_masses hFacts hPoint hSigned hAbsolute
  have hTaylor := branchTaylor_of_remainder hRemainder hTransfer

  have hBounds := branchBounds_of_cube hCube hOverlap hCenter hBound hReplicas hSpinKernel
  have hFinite := branchFinite_of_taylor hWeight hBounds hTaylor
  have hPrefixRule := branchPrefixRule_of_atoms hAtoms hPrefix hReplicas hSpinKernel

  have hFresh := branchFresh_of_snoc hSnoc hFreshValue hFreshNorm
  have hTerm := branchTerm_of_indices hLocality hTermCylinder hIndices hTermValue
  have hLink := branchLink_of_fresh hWeight hBounds hFinite hPrefixRule hTerm hFresh

  have hPointMajor := branchPointMajor_of_squares hWeight hReciprocal hSquares hRatio hMajor
  have hIncident := branchIncident_of_variance hVariance hLinearMoment hGaussian
  have hMoment := branchMoment_of_incident hWeight hPointMajor hIncident hMixture
  have hDom := branchDom_of_moment hMoment hSection hOuter
  have hControl := branchControl_of_link hDom hMoment hLink hBounds hSizes hTerm hPrefixRule
    hMeasured hCoeffMeas hNormMeas

  have hRegular := branchRegular_of_measured hMeasured hQMeas hFinite
  have hTiltSections := branchTiltSections_of_regular hRegular hFieldSections hMeasured hQMeas
  have hLocalError := branchLocalError_of_scalar hFieldMoments hTiltSections hScalarError
    hScaleError hBounds hMoment hFinite
  have hExpansion := branchExpansion_of_local hLocalError hTiltSections hIterLinear hIterBound
    hConstants hControl hMoment hBounds

  have hLayout := branchLayout_of_edge hEdge hIndex
  have hSplit := branchSplit_of_layout hLayout hReindex hBlocks hScale
  have hEnergy := branchEnergy_of_layout hLayout hWeightsOnEdge hEnergySum hExtension

  have hSingle := branchSingle_of_energy hEnergy hUnnormalized hPartition hSingleRatio hExtension
    hWeight
  have hDensity := branchDensity_of_single hSingle hLift hExtension hGate hFiber hFiberMass

  have hPosLaw := branchPosLaw_of_density hDensity hAgree hPositive
  have hCovLaw := branchCovLaw_of_flip hFlipLaw hFlipSigns hFlipTest hAgree hPosLaw hRelabel
    hTestCylinder hLocality hPrefixRule hGauge
  have hReduction := branchReduction_of_split hRegular hSplit hSplitIntegral hPiece hCovLaw hDouble

  have hLipschitz := branchLipschitz_of_cap hCap hCapLip hPhase hWave
  have hShift := branchShift_of_square hLikelihood hSquare hTranslation
  have hPointShift := branchPointShift_of_shift hShift hCap hLikelihood hCapError hRegular
    hArgument hPiece hSplitIntegral hSplit
  have hCompare := branchCompare_of_reduction hReduction hCap hTiltSections hIterDiff hPointShift

  have hLimit := branchLimit_of_compare hLipschitz hFactorLimit hMeanCap hSize hRemove hCompare
    hFactor
  have hExtract := branchExtract_of_expansion hExpansion hSize hLimit hTriangle hAverage hConstant
    hLinear
  exact branch_of_extract hControl hExtract

end Parisi
