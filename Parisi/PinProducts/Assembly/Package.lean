module
public import Parisi.PinProducts.Assembly.Gaussian
public import Parisi.PinProducts.Assembly.Edges
public import Parisi.PinProducts.Assembly.Numerator
public import Parisi.PinProducts.Assembly.Likelihood
public import Parisi.PinProducts.Assembly.Orders
public import Parisi.PinProducts.Assembly.Observables
public import Parisi.PinProducts.Assembly.Integration
public import Parisi.PinProducts.Assembly.Identity
public import Parisi.PinProducts.Assembly.Finish
public import Parisi.Packages.Interface

public section
namespace Parisi
open Contracts

theorem PinProducts_of_leaves
    (expTest : PPGExpTestStatement) (factor : PPGTiltFactorStatement)
    (powerTest : PPGPowerTestStatement) (fourth : PPGExpandFourthStatement)
    (slope : PPGSlopeBoundStatement) (poly : PPGPolynomialBoundStatement)
    (count : PPGCountFactorsStatement) (root : PPGFourthRootStatement) (iidProd : PPGIidStatement)
    (density : PPDensityStatement) (clip : PPClippedStatement)
    (inc : PPIncreasingStatement) (lim : PPSignedLimitStatement)
    (amplitude : PPEAmplitudeStatement) (incident : PPEIncidentStatement)
    (endpoints : PPEEndpointsStatement) (inner : PPEInnerCardStatement)
    (marks : PPEMarksStatement) (charge : PPECountStatement)
    (noSplit : PPENoSplitStatement) (noMerge : PPENoMergeStatement)
    (inside : PPEInsideSlopeStatement) (boundary : PPEBoundarySlopeStatement)
    (away : PPEAwaySlopeStatement) (responses : PPEResponsesStatement) (extract : PPEExtractStatement)
    (pattern : PPNPatternStatement) (events : PPNEventWeightStatement) (cond : PPNConditionStatement)
    (shift : PPNAtomShiftStatement) (zero : PPNZeroShiftStatement)
    (leaf : PPNLeafEvalStatement) (extra : PPNExtraStatement)
    (zeroMeas : PPNZeroMeasurableStatement) (atoms : PPNFromAtomsStatement)
    (test : PPNTestStatement) (column : PPNColumnStatement) (force : PPNExtraForceStatement)
    (tilt : PPNTiltStatement) (block : PPNBlockStatement)
    (sz : PPSizeStatement) (degree : PPDegreeStatement) (cover : PPCoverTestStatement)
    (sq : PPSquarefreeStatement) (perm : PPPermImageStatement) (cnt : PPCountStatement)
    (reorder : PPReorderStatement)
    (char : PPCharStatement) (avg : PPAverageStatement) (bounds : PPAtomBoundsStatement)
    (chars : PPCharTestStatement) (ev : PPReplicaEvalStatement) (atomSum : PPAtomSumStatement)
    (sum : PPFiniteSumStatement) (support : PPIncidentStatement) (tilts : PPTiltSumStatement)
    (expand : PPTupleExpansionStatement) (marked : PPMarkedSumStatement)
    (cancel : PPCancelStatement) (budget : PPBudgetStatement) (cost : PPRestoreCostStatement)
    (fit : PPFitStatement) (useR : PPRemovalUseStatement) : PinProductsPackageStatement := by
  intro coef lik remove gauss rep _scales
  have g := PPGProduct_of_leaves gauss expTest factor powerTest fourth slope poly count root iidProd
  have select := PPESelect_of_leaves incident endpoints inner marks charge noSplit noMerge
    inside boundary away responses extract
  have model := PPNModel_of_steps amplitude pattern events cond shift zero leaf extra zeroMeas
    atoms test column force tilt block
  have liftW := PPLift_of_truncation density clip inc lim
  have ord := PPOrders_of_steps sz degree cover sq perm cnt
  have obs := PPObservables_of_steps rep char avg bounds chars ev
  have evalD := PPBlockEval_of_pieces model sum support tilts expand (PPPiece_of_lift liftW obs)
  have good := PPGoodValue_of_replica density model obs atomSum marked
  have term := PPSelectedTerm_of_values evalD good reorder
  have idn := PPIdentity_of_selection lik model g select support ord term (PPFold_of_orders sum)
  exact PPFinish_of_bounds char ord obs cancel budget useR cost fit idn coef remove

end Parisi
