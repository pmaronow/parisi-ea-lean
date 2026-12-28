module
public import Parisi.PinRemoval.Assembly.Finite
public import Parisi.PinRemoval.Assembly.Marks
public import Parisi.PinRemoval.Assembly.Cut
public import Parisi.PinRemoval.Assembly.Limit
public import Parisi.Packages.Interface
import Mathlib.Tactic.NormNum

public section
namespace Parisi
open Contracts

theorem pinRemoval_of_uniform (h : pinRemovalUniformStatement) : PinRemovalPackageStatement := by
  intro aux heat _ spin rep
  refine ⟨3, by norm_num, ?_⟩
  intro p d L B n hn F hF hfirst _ hi P _
  exact h heat spin rep p d L P B n F (aux p d L) hn hF hfirst hi

theorem pinRemovalPackage_of_leaves
    (mass : pinRemovalMassStatement)
    (joint : pinRemovalJointStatement)
    (average : pinRemovalAverageStatement)
    (smooth : pinRemovalSmoothStatement)
    (axis : pinRemovalAxisStatement)
    (prod : pinRemovalProductStatement)
    (center : pinRemovalCenterStatement)
    (both : pinRemovalBothStatement)
    (directions : pinRemovalDirectionsStatement)
    (dom : pinRemovalDomStatement)
    (rank : pinRemovalRankOneStatement)
    (linear : pinRemovalLinearityStatement)
    (sum : pinRemovalSumStatement)
    (coef : pinRemovalCoefStatement)
    (integrate : pinRemovalIntegralStatement)
    (half : pinRemovalHalfStatement)
    (flat : pinRemovalFlattenStatement)
    (restrict : pinRemovalRestrictStatement)
    (visit : pinRemovalVisitStatement)
    (energy : pinRemovalEnergyStatement)
    (pairing : pinRemovalPairingStatement)
    (budget : pinRemovalBudgetStatement)
    (endpoints : pinRemovalEndpointsStatement)
    (weight : pinRemovalWeightStatement)
    (base : pinRemovalBaseStatement)
    (envelope : pinRemovalEnvelopeStatement)
    (weightMeas : pinRemovalWeightMeasStatement)
    (massMeas : pinRemovalMassMeasStatement)
    (valueMeas : pinRemovalValueMeasStatement)
    (liftBound : pinRemovalLiftStatement)
    (pairSum : pinRemovalPairSumStatement)
    (marginal : pinRemovalMarginalStatement)
    (boxLimit : pinRemovalBoxStatement)
    (fallback : pinRemovalFallbackStatement)
    (numerator : pinRemovalNumeratorStatement)
    (ratio : pinRemovalRatioStatement)
    (atoms : pinRemovalAtomsStatement)
    (piLaw : pinRemovalPiStatement)
    (firstSlots : pinRemovalFirstStatement)
    (dct : pinRemovalDctStatement) : PinRemovalPackageStatement := by
  have test := pinRemovalTest_of_joint joint average
  have derivs := pinRemovalDerivs_of_axis axis prod center both directions
  have combine := pinRemovalCombine_of_linear rank linear
  have trace := pinRemovalTrace_of_combine combine sum
  have bound := pinRemovalBounded_of_coef average test coef
  have path := pinRemovalPath_of_derivs mass smooth derivs dom trace bound integrate half
  have fin := pinRemovalFinite_of_path path
  have projection := pinRemovalProjection_of_flat flat restrict
  have gram := pinRemovalGram_of_pairing visit pairing budget
  have means := pinRemovalMeans_of_energy visit energy projection endpoints mass smooth test
  have marks := pinRemovalMarks_of_finite fin gram means
  have tilt := pinRemovalTilt_of_mass mass
  have cutBound := pinRemovalCutBound_of_tilt weight base tilt test envelope
  have meas := pinRemovalCutMeas_of_weight weightMeas massMeas valueMeas
  have cond := pinRemovalConditional_of_marks weight base envelope marks
  have tree := pinRemovalTree_of_conditional liftBound meas cutBound cond
  have cut := pinRemovalCut_of_tree liftBound meas cutBound tree
  have spins := pinRemovalSpinSum_of_pairs pairSum marginal
  have series := pinRemovalSeries_of_box boxLimit fallback
  have realized := pinRemovalRealized_of_atoms atoms firstSlots piLaw
  have pointwise := pinRemovalPointwise_of_series series numerator ratio spins realized
  have lim := pinRemovalLimit_of_pointwise meas cutBound pointwise dct
  exact pinRemoval_of_uniform (pinRemovalUniform_of_limit cut lim)

end Parisi
