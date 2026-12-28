module
public import Parisi.Typical.Assembly.Empirical
public import Parisi.Typical.Assembly.Geometry
public import Parisi.Typical.Assembly.Regression
public import Parisi.Typical.Assembly.Density
public import Parisi.Typical.Assembly.Tests
public import Parisi.Typical.Assembly.Mixture
public import Parisi.Packages.Interface

public section
namespace Parisi

theorem typicalPackage_of_leaves
    (top : TypicalTopologyStatement)
    (finite : TypicalFiniteLawStatement)
    (weak : TypicalWeakSubseqStatement)
    (transfer : TypicalClosedTransferStatement)
    (arrays : TypicalGramArraysStatement)
    (mass : TypicalConcentrationStatement)
    (perm : TypicalPermutationStatement)
    (row : TypicalRowBoundStatement)
    (diagTest : TypicalDiagTestStatement)
    (diagZero : TypicalDiagZeroStatement)
    (form : TypicalTwoFormStatement)
    (clip : TypicalClipStatement)
    (back : TypicalReencloseStatement)
    (gramUnit : TypicalReducedGramStatement)
    (permUnit : TypicalReducedPermStatement)
    (lipTest : TypicalLipschitzStatement)
    (cyl : TypicalCylindersStatement)
    (expand : TypicalCovExpandStatement)
    (complexWeak : TypicalWeakComplexStatement)
    (pullMean : TypicalPullMeanStatement)
    (pullError : TypicalPullErrorStatement)
    (interp : TypicalInterpolateStatement)
    (lattice : TypicalLatticeStatement)
    (chars : TypicalCharactersStatement)
    (sep : TypicalSeparateStatement)
    (span : TypicalStarSpanStatement)
    (stone : TypicalStoneStatement)
    (param : TypicalParamIntegralStatement)
    (joint : TypicalJointIntegralStatement)
    (contrast : TypicalContrastLinearStatement)
    (linear : TypicalLinearIntegralStatement)
    (extendSpan : TypicalExtendSpanStatement)
    (restore : TypicalRestoreStatement)
    (fill : TypicalFillStatement)
    (trunc : TypicalTruncLimitStatement)
    (cast : TypicalRealCastStatement)
    (uncenter : TypicalUncenterStatement)
    (expansion : TypicalExpandContrastStatement)
    (entry : TypicalPairEntryStatement)
    (count : TypicalContrastCountStatement)
    (clamp : TypicalClampMapStatement)
    (undo : TypicalUndoEmbedStatement)
    (transport : TypicalTransportStatement) :
    Contracts.TypicalPackageStatement := by
  have extract := typicalExtract_of_subseq top finite weak
  have supp := typicalSupport_of_zero top typicalZero_of_integral
  have closed := typicalClosed_of_support top supp transfer
  have gram := typicalGramClosed_of_constraints arrays mass perm
  have rows := typicalRowLimit_of_bound row
  have diag := typicalDiagonal_of_loss rows diagTest diagZero
  have geom := typicalGeometry_of_profile closed supp gram diag
  have bound := typicalBounded_of_twoForm form
  have unit := typicalUnit_of_bounded bound clip arrays back gramUnit permUnit
  have cov := typicalCovWeak_of_expand expand complexWeak
  have defects := typicalDefects_of_cov cyl cov
  have ambient := typicalAmbient_of_vanishing lipTest defects
  have pull := typicalPull_of_enclose clip cyl pullMean pullError
  have reg := typicalRegressionLimit_of_geometry supp geom unit ambient pull
  have upper := typicalUpperDense_of_lattice interp lattice
  have fourier := typicalFourierDense_of_stone chars sep span stone
  have up := typicalUpperMap_of_projections
  have meanCont := typicalMeanCont_of_param param up
  have cont := typicalCenteredCont_of_integral param up meanCont joint
  have lin := typicalCenteredLinear_of_contrast up contrast linear
  have old := typicalOldLimit_of_dense upper meanCont cont
  have allTests := typicalAllTests_of_span old fourier extendSpan cont lin
  have lift := typicalBlockLift_of_restore restore
  have det := typicalDetermination_of_fill fill trunc
  have dense := typicalDense_of_allTests allTests lift up cast expand uncenter
  have mean := typicalContrastMean_of_pair expansion entry count
  have gg := typicalGG_of_contrast expansion mean fill
  have idTests := typicalIdentify_of_dense dense det gg
  have rep := typicalOnSupport_of_classification reg idTests
  have pair := typicalPair_of_enclose clip
  have marginal := typicalParameter_of_projection
  have recover := typicalRecover_of_marginal clip marginal clamp undo
  have inv := typicalInverse_of_recover rep recover
  have mix := typicalMixture_of_transport top marginal pair inv transport
  exact typical_of_mixture extract typicalRegularSubseq_of_strictMono mix

end Parisi
