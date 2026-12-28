module
public import Parisi.GuerraFinite.Assembly.Covariance
public import Parisi.GuerraFinite.Assembly.Images
public import Parisi.GuerraFinite.Assembly.Cuts
public import Parisi.GuerraFinite.Assembly.Marks
public import Parisi.GuerraFinite.Assembly.Corrections
public import Parisi.GuerraFinite.Assembly.Exchange
public import Parisi.GuerraFinite.Assembly.Bonds
public import Parisi.GuerraFinite.Assembly.Sections
public import Parisi.GuerraFinite.Assembly.Endpoints
public import Parisi.GuerraFinite.Assembly.Restrictions
public import Parisi.Packages.Interface

public section
namespace Parisi
open Contracts

theorem guerraFinitePackage_of_leaves
    (hEdgeSquare : GFEdgeSquareStatement)
    (hBondScale : GFBondScaleStatement)
    (hChildBlock : GFChildBlockStatement)
    (hTelescope : GFTelescopeStatement)
    (hSelect : GFSelectStatement)
    (hPack : GFPackStatement)
    (hTreeLinear : GFTreeLinearStatement)
    (hTreeGram : GFTreeGramStatement)
    (hAddColumns : GFAddColumnsStatement)
    (hMarginal : GFMarginalStatement)
    (hListLaw : GFListLawStatement)
    (hExhaust : GFExhaustStatement)
    (hCutIntegral : GFCutIntegralStatement)
    (hTerminalLip : GFTerminalLipStatement)
    (hPayEnvelope : GFPayEnvelopeStatement)
    (hSiteStep : GFSiteStepStatement)
    (hPayCons : GFPayConsStatement)
    (hRootMean : GFRootMeanStatement)
    (hAffineStep : GFAffineStepStatement)
    (hCdfIntegral : GFCdfIntegralStatement)
    (hIndicatorValue : GFIndicatorValueStatement)
    (hMomentIntegral : GFMomentIntegralStatement)
    (hTopMass : GFTopMassStatement)
    (hListGrid : GFListGridStatement)
    (hGridFold : GFGridFoldStatement)
    (hRollShift : GFRollShiftStatement)
    (hLogControl : GFLogControlStatement)
    (hMeasJoint : GFMeasJointStatement)
    (hJointInt : GFJointIntStatement)
    (hForest : GFForestStatement)
    (hReorder : GFReorderStatement)
    (hProdSum : GFProdSumStatement)
    (hLogSumInt : GFLogSumIntStatement)
    (hOldInt : GFOldIntStatement)
    (hCommon : GFCommonStatement)
    (hShiftPoint : GFShiftPointStatement)
    (hSpinRef : GFSpinRefStatement)
    (hLeafInt : GFLeafIntStatement)
    (hSpinProduct : GFSpinProductStatement)
    (hSpinA : GFSpinAStatement)
    (hSpinB : GFSpinBStatement)
    (hIpMoments : GFIpMomentsStatement)
    (hIpLimit : GFIpLimitStatement) :
    GuerraFinitePackageStatement := by
  intro wi nr fr mark pw atom gauss sm
  have bond := gfCompletedGram_of_edges hEdgeSquare hBondScale
  have pref := gfPrefix_of_block hChildBlock hTelescope
  have shared := gfSharedValues_of_prefix pref
  have order := gfCovOrder_of_telescope hTelescope
  have tree := gfTreeImage_of_rows hSelect hPack hTreeLinear hTreeGram
  have ia := gfImageA_of_tree tree hPack hAddColumns bond shared
  have ib := gfImageB_of_tree tree shared
  have bounds := gfProcessBounds_of_marginals hMarginal hIpMoments hIpLimit hLogControl
  have val := gfCutValue_of_list hListLaw hCutIntegral
  have cuts := gfCutComparison_of_limits val hCutIntegral hExhaust
  have avg := gfJointAverage_of_forest hMeasJoint hJointInt hForest
  have exch := gfExchange_of_joint avg hReorder
  have cmp := gfIntegratedComparison_of_cuts cuts avg
  have recEq := gfSiteRec_of_step hSiteStep hPayCons gfRollLip_of_smoothing
  have markEq := gfMarkValue_of_rec hPayEnvelope recEq
  have liftEq := gfLeafLift_of_spin hSpinRef hLeafInt
  have sec := gfAtSection_of_marks liftEq markEq
  have sa := gfSectionA_of_spin sec gfGaps_of_grid hSpinA
  have sb := gfSectionB_of_spin sec gfGaps_of_grid hTerminalLip hSpinProduct hSpinB
  have shift := gfShift_of_independent hPack gfUnpack_of_pack hProdSum hLogSumInt hOldInt
    hCommon hShiftPoint
  have affine := gfAffineRoll_of_step hAffineStep
  have linear := gfLinearValue_of_cdf hAffineStep affine hCdfIntegral hIndicatorValue
    hTelescope hMomentIntegral gfGaps_of_grid
  have scalar := gfGridValue_of_fold gfRollLip_of_smoothing hTerminalLip gfGaps_of_grid
    hTopMass hListGrid hGridFold hRollShift
  have ea := gfEndpointA_of_section exch sa gfGaps_of_grid gfRollLip_of_smoothing hRootMean
    shift hProdSum linear
  have eb := gfEndpointB_of_section exch sb gfGaps_of_grid gfRollLip_of_smoothing hTerminalLip
    hRootMean scalar
  have grid := gfAtGrid_of_endpoints ia ib order bounds cmp ea eb gfFinish_of_positive_size
  exact gfFinite_of_grid grid wi nr fr mark pw atom gauss sm

end Parisi
