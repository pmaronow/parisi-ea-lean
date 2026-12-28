module
public import Parisi.Lower.Assembly.Topology
public import Parisi.Lower.Assembly.Blocks
public import Parisi.Lower.Assembly.Tests
public import Parisi.Lower.Assembly.Field
public import Parisi.Lower.Assembly.Expansion
public import Parisi.Packages.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Contracts

theorem lowerPackage_of_leaves
    (arrays : LowerGramClosedStatement)
    (carrier : LowerCarrierClosedStatement)
    (invariant : LowerInvariantClosedStatement)
    (extendTest : LowerExtendTestStatement)
    (inc : LowerInclusionStatement)
    (image : LowerGramImageStatement)
    (invImage : LowerInvariantImageStatement)
    (term : LowerTerminalStatement)
    (growth : LowerBlockGrowthStatement)
    (kernel : LowerKernelStatement)
    (changeBox : LowerBlockChangeStatement)
    (sqTest : LowerSquareTestStatement)
    (pull : LowerSquareInclusionStatement)
    (marginal : LowerSquareMarginalStatement)
    (meanBound : LowerMeanBoundStatement)
    (net : LowerCompactNetStatement)
    (dom : LowerDominatedStatement)
    (penalty : LowerIntegratePenaltyStatement)
    (rowDefect : LowerRowDefectStatement)
    (transfer : LowerOneSidedStatement) :
    LowerPackageStatement := by
  intro profile permute typical evaluation recursion minimum classification weak
  have locus := lowerLocus_of_closed arrays carrier invariant
  have extI := lowerCavityExtension_of_locus evaluation locus extendTest
  have gram := lowerEnclosedGram_of_inclusion classification arrays inc image invImage
  have data := lowerBlockData_of_growth growth kernel
  have blocks := lowerEventuallyBlocks_of_positive evaluation gram term data inc
    (lowerBlockEquality_of_inclusion inc) changeBox
  have enclosedValue := lowerEnclosedValue_of_blocks evaluation recursion gram blocks
  have orderInt := lowerOrderIntegral_of_weak weak
  have site := lowerDeletedSite_of_profile profile
  have test := lowerDeletedTest_of_extension site extI gram enclosedValue recursion orderInt
  have point := lowerPointwise_of_test test
  have enclosedSq := lowerEnclosedSquare_of_marginal classification inc pull marginal
  have momentInt := lowerMomentIntegral_of_continuous orderInt
  have square := lowerSecondLimit_of_test profile sqTest enclosedSq momentInt
  have cavity := lowerCavityBounds_of_evaluation evaluation term
  have bar := lowerBarBounds_of_site site cavity meanBound (lowerMeanLip_of_bound meanBound)
  have env := lowerEnvelopeIntegral_of_gaussian
  have field := lowerFieldLimit_of_pointwise point bar env net dom
  have trial := lowerTrialRegular_of_cavity weak recursion gram cavity orderInt
  have joint := lowerJointIntegral_of_envelope trial env
  have swap := lowerInterchange_of_joint joint
  have value := lowerValue_of_interchange swap momentInt penalty
  have expansion := lowerExpansion_of_limits field square (lowerRowLimit_of_defect rowDefect)
    lowerCorrection_of_definitions value
  have along := lowerAlongMixture_of_expansion expansion (lowerTrialBound_of_minimum minimum value)
    (lowerSignError_of_permutations permute) transfer
  have ev := lowerEventual_of_typical typical lowerRegularSubsequence_of_monotone along
  exact lower_of_limits ev field square expansion

end Parisi
