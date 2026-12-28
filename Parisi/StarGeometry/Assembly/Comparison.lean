module
public import Parisi.StarGeometry.Statements.Comparison
public import Parisi.Packages.Interface
public import Parisi.StarGeometry.Assembly.Design
public import Parisi.StarGeometry.Assembly.Rates
public import Parisi.StarGeometry.Assembly.Sampling
public import Parisi.StarGeometry.Assembly.Moments
public import Parisi.StarGeometry.Assembly.Walsh

public section
open Filter
namespace Parisi
open Spatial Contracts

theorem sgMomentBound_of_parts (rawBound : sgMomentRawStatement)
    (absorb : sgAbsorbStatement) : sgMomentBoundStatement := by
  intro g rep p C d L B j hC hD h0 he transfer
  refine (rawBound g rep p C d L B j hC h0 he transfer).trans
    (absorb C (Real.log d.val) B.card j (2*j) hC hD (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_)
  simp

theorem sgReferenceBound_of_parts (rawBound : sgReferenceRawStatement)
    (absorb : sgAbsorbStatement) (cost : sgBudgetStatement) : sgReferenceBoundStatement := by
  intro rep p C d L m n B W S hC hD fp blocks transfer F hu hs
  refine (rawBound rep p C d L m n B W S hC fp blocks transfer F hu hs).trans
    (absorb C (Real.log d.val) (starBudget m n) 0 (m*n) hC hD (Nat.cast_nonneg _) le_rfl ?_)
  simpa only [mul_zero, add_zero] using cost m n

theorem sgPackage_of_parts (design : sgDesignStatement) (moment : sgMomentBoundStatement)
    (reference : sgReferenceBoundStatement) (small : sgSmallStatement) :
    StarGeometryPackageStatement := by
  intro products g rep _ p
  obtain ⟨C, hC, threshold⟩ := products p
  have pos : 0 < 2 * (C + 1) := mul_pos zero_lt_two (add_pos hC zero_lt_one)
  refine ⟨2*(C+1), pos, ?_⟩
  apply (threshold.and (small _ pos)).mono
  rintro d ⟨transfer, hD, hroot, decay⟩ L
  constructor
  · intro j B _ h0 he hb
    have h := moment g rep p C d L B j hC hD h0 he (transfer L B hb)
    exact ⟨h, fun hB hj => h.trans
      (decay B.card j (Nat.cast_nonneg _) (Nat.cast_nonneg _) hB hj)⟩
  · intro m n hm hn hd
    obtain ⟨B, W, S, fp, blocks⟩ := design g d L m n hm hn hd
    refine ⟨B, W, fp, ?_⟩
    let b : ℝ := starBudget m n
    have size : (B.card:ℝ) ≤ b := Nat.cast_le.mpr fp.2.2.2.2.2.2.2
    have full := fun hb : b ≤ Real.sqrt (Real.log d.val) =>
      reference rep p C d L m n B W S hC hD fp blocks (transfer L B (size.trans hb))
    constructor
    · intro hb
      simpa only [sgRate, add_zero] using full hb
    · intro hb F hu hs
      exact (full (hb.trans hroot) F hu hs).trans
        (decay b 0 (Nat.cast_nonneg _) le_rfl hb (Real.sqrt_nonneg _))

theorem sgPackage_of_leaves
    (fresh : sgFreshStatement) (axes : sgAxisStatement) (refs : sgRefCoordsStatement)
    (stars : sgStarCoordsStatement) (sep : sgSeparateStatement) (avoid : sgAvoidStatement)
    (sizes : sgRefsSizeStatement) (cut : sgCutStatement) (edges : sgEdgesStatement)
    (cover : sgCoverStatement) (cross : sgCrossStatement) (basic : sgPinsBasicStatement)
    (near : sgNearStatement) (sSize : sgStarSizeStatement) (bSize : sgPinsSizeStatement)
    (kernel : sgKernelIntegralStatement) (marks : sgMarksStatement) (energy : sgEnergyStatement)
    (boltz : sgGibbsMeasStatement) (pos : sgPinPositiveStatement)
    (condition : sgConditionStatement) (support : sgSupportStatement)
    (finite : sgFiniteTestStatement) (bounded : sgBoundedStatement)
    (lin : sgLinearStatement) (tri : sgTriangleStatement)
    (mono : sgRateMonoStatement) (absorb : sgAbsorbStatement) (cost : sgBudgetStatement)
    (large : sgLogLargeStatement) (powerCost : sgPowerCostStatement) (decay : sgDecayStatement)
    (ks : sgKSumStatement) (mass : sgWeightMassStatement) (row : sgGradRowStatement)
    (words : sgWordMassStatement) (distribute : sgDistributeStatement)
    (size : sgToggleSizeStatement) (value : sgToggleValueStatement)
    (anchors : sgAnchorsStatement) (slots : sgSlotsStatement)
    (ext : sgExtendStatement) (counts : sgCountsStatement) (tests : sgWalshTestStatement)
    (slice : sgSliceStatement) (tensor : sgTensorStatement) (delta : sgDeltaStatement)
    (invert : sgInversionStatement) (bound : sgHatBoundStatement) (charge : sgChargeStatement) :
    StarGeometryPackageStatement := by
  have fp := sgFootprint_of_parts axes refs stars avoid sizes edges basic near sSize bSize
  have blocks := sgBlocks_of_parts axes stars sep cut edges cover cross basic
  have sample := sgSampling_of_parts (sgExtra_of_parts kernel marks) energy boltz pos condition support
  have integ := sgIntegrals_of_parts kernel sample finite bounded
  have sum := sgSum_of_parts sample integ lin tri
  have power := sgPower_of_parts ks mass row words distribute (sgParity_of_parts size value)
  have moment := sgMomentRaw_of_parts power slots (sgPairRate_of_parts (sgPairBlock_of_parts cut anchors) mono) sum
  have walsh := sgWalshExpansion_of_parts ext counts tests
    (sgWalshKernel_of_parts ext slice tensor delta) invert bound
  have reference := sgReferenceRaw_of_parts walsh (sgMaskRate_of_parts charge mono) sum
  exact sgPackage_of_parts (sgDesign_of_parts fresh fp blocks)
    (sgMomentBound_of_parts moment absorb)
    (sgReferenceBound_of_parts reference absorb cost)
    (sgSmall_of_parts large powerCost decay)

end Parisi
