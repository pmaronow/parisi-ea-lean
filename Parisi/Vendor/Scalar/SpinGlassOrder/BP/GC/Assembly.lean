-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements

public section

set_option autoImplicit false

namespace SpinGlass.BP.GC

open GRID0 Set

theorem assembly
    (hGrid : GridCellInduction)
    (hCDF : CumulativeOnCells)
    (hAction : KernelAction)
    (hTerminal : TerminalDerivatives)
    (hContinuation : ContinuationThroughTerminal)
    (hWeights : ContinuationWeights)
    (hSlice : CellPotentialSlice)
    (hSpatial : StripSpatialJets)
    (hTime : StripTimeJets)
    (hCommute : StripPartialCommutation)
    (hTests : CellSpatialTests)
    (hProduct : TransitionProductRule)
    (hMagGenerator : MagnetizationGenerator)
    (hHessGenerator : HessianGenerator)
    (hGeometry : HessianGeometry)
    (hSquare : ConditionalHessianSquare)
    (hIntegrate : IntegrateAcrossCells)
    (hMartingale : MagnetizationMartingale)
    (hMatrix : ConditionalMatrixIncrements)
    (hSpinCovariance : SpinCovariance)
    (hCovariance : CovarianceIncrement)
    (hPositive : ConditionalMatrixPositivity)
    (hOrder : HessianCovarianceOrder)
    (hHistory : HistoryExpectation)
    (hReplica : ReplicaOverlap)
    (hAverage : AveragedHessianSquare)
    (hFubini : InitialExpectationIntegral)
    (hIncrements : TraceIncrements)
    (hRegularity : TraceRegularity)
    (hTerminalTrace : TerminalTrace) :
    SpinGlass.BP.GRID0.GridCovariance := by
  intro hKernel V _ p hp
  have hOne : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hOneAfter (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) : (1 : ℝ) ∈ Icc q 1 :=
    ⟨hq.2, le_rfl⟩
  have hCells := hSlice hKernel V p hp
  have hTestsP := hTests hSpatial hTime V p hCells
  have hMag := hMagGenerator hKernel hSpatial hTime hCommute V p hp hCells
  have hHess := hHessGenerator hSpatial hTime hCommute V p hCells hMag
  have hGeometryP := hGeometry hGrid hSpatial hTime hCommute V p hCells
  have hSquareP := hSquare hKernel hGrid hCDF hProduct V p hp hTestsP
  have hMart := hMartingale hKernel hAction hGrid hIntegrate V p hp hTestsP hMag
  have hMoments := hMatrix hKernel hAction hCDF hProduct hGrid hIntegrate V p hp
    hTestsP hMag hHess hGeometryP hSquareP
  have hAtOne := hTerminal V p hp
  have hThrough := hContinuation V p hp
  have hAtSameTime :=
    (hAction hKernel V p hp 1 hOne 1 (hOneAfter 1 hOne)).2.2 rfl
  have hMean (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) (b : Bond V → ℝ) (x : V → ℝ) (i : V) :
      p.magnetization b q x i = p.continuation b q x (fun σ ↦ spin σ i) := by
    have hTerminalMean (y : V → ℝ) :
        p.magnetization b 1 y i = finiteGibbsMean (Sum.elim b y) (fun σ ↦ spin σ i) := by
      rw [(hAtOne b y).1 i, hThrough 1 hOne b y, hAtSameTime]
    calc
      _ = p.transition b q 1 x (fun y ↦ p.magnetization b 1 y i) :=
        (hMart q hq b x 1 (hOneAfter q hq) i).symm
      _ = p.transition b q 1 x (fun y ↦ finiteGibbsMean (Sum.elim b y) (fun σ ↦ spin σ i)) :=
        congrArg (p.transition b q 1 x) (funext hTerminalMean)
      _ = _ := (hThrough q hq b x (fun σ ↦ spin σ i)).symm
  have hWeightsP := hWeights hKernel hAction hContinuation V p hp
  have hCovFacts := hSpinCovariance V p hWeightsP
  have hCov := hCovariance hKernel hAction hContinuation V p hp hCovFacts hMean
  have hOverlap := hReplica hKernel hAction hHistory V p hp hWeightsP hMean
  obtain ⟨hSlope, hSlopeNonneg⟩ :=
    hAverage hKernel hAction hHistory V p hp hGeometryP hSquareP
  obtain ⟨hSlopeIntegrable, hWeightedIntegrable, hTraceIncrements⟩ :=
    hIncrements hKernel hAction hCDF hHistory hFubini V p hp hGeometryP hSquareP hMoments
      (fun q hq ↦ (hOverlap q hq).1)
  obtain ⟨hMonotone, hOverlapAC, hHessianAC, hCellDerivatives⟩ :=
    hRegularity hCDF V p hp hSlope hSlopeNonneg hSlopeIntegrable hWeightedIntegrable hTraceIncrements
  refine ⟨?_, hOverlap, hSlope, hMonotone, hOverlapAC, hHessianAC, hCellDerivatives,
    hTerminalTrace hKernel hAction hHistory hTerminal V p hp hCovFacts (hOverlap 1 hOne).1⟩
  intro q hq b x
  obtain ⟨hTerminalPositive, hSquarePositive⟩ :=
    hPositive hKernel V p hp hGeometryP hCovFacts q hq b x
  have hTerminalHessian (y : V → ℝ) : p.hessian b 1 y = p.covariance b 1 y :=
    (hAtOne b y).2
  obtain ⟨hScale, hLower, hUpper⟩ :=
    hOrder hCDF V p hp hCovFacts q hq b x hTerminalPositive hSquarePositive (by
      intro i j
      have hq1 := hOneAfter q hq
      obtain ⟨hInt, hWeighted⟩ := (hSquareP q hq b x i j).2 1 hq1
      obtain ⟨hMM, hD⟩ := hMoments q hq b x 1 hq1 i j
      exact ⟨hInt, hWeighted, hCov q hq b x 1 hq1 i j hMM, by
        simpa only [hTerminalHessian] using hD⟩)
  refine ⟨hMean q hq b x, ?_, hScale, hLower, hUpper, hCovFacts.le_card q hq b x, ?_⟩
  · rintro rfl
    exact hTerminalHessian x
  · intro r hr i j
    obtain ⟨hInt, hWeighted⟩ := (hSquareP q hq b x i j).2 r hr
    obtain ⟨hMM, hD⟩ := hMoments q hq b x r hr i j
    exact ⟨hInt, hWeighted, hMart q hq b x r hr i, hMM, hD, hCov q hq b x r hr i j hMM⟩

end SpinGlass.BP.GC
