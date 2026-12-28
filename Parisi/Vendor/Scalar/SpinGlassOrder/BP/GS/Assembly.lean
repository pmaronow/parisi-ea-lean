-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.BP.GS

open GRID0 MeasureTheory Set
open scoped Classical Interval

private theorem energy_eq_initial_sub_penalty (hHistory : InitialHistoryFormula)
    {V : Type} [Fintype V] {p p' : Trial V} (hp : p.Valid)
    (hLevels : p'.levels = p.levels) (hVariances : p'.variances = p.variances) :
    p'.energy = p.expectAt 0 (fun b x ↦ p'.potential b 0 x) / Fintype.card V -
      (p.variances.2.1 / 2) * (∫ r in (0 : ℝ)..1, r * cumulative p'.law r) := by
  have hHead := hp.2.2.1
  have hSorted := hp.2.2.2.2.1
  have hList : 0 :: p.levels.filter (fun r ↦ (0 : ℝ) < r) = p.levels := by
    cases hLevels' : p.levels with
    | nil => simp [hLevels'] at hHead
    | cons q tail =>
      have hq : q = 0 := by simpa [hLevels'] using hHead
      subst q
      rw [hLevels'] at hSorted
      have hTail : tail.filter (fun r ↦ (0 : ℝ) < r) = tail :=
        List.filter_eq_self.mpr (fun r hr ↦ decide_eq_true ((List.pairwise_cons.mp hSorted).1 r hr))
      simp [hTail]
  have hPotential (b : Bond V → ℝ) (x : V → ℝ) :
      p'.potential b 0 x = finiteGridValue b p.variances.2.1 p'.law p.levels x := by
    unfold Trial.potential Trial.tailAt
    rw [hVariances, hLevels, hList]
  rw [hHistory V p hp 0 (by norm_num)]
  simp only [Trial.transition, Trial.segment, ite_true, gridHistoryMean, hPotential,
    Trial.energy, finiteGridTrial, hVariances, hLevels]

private theorem positive_atom_mem_levels {V : Type} {p : Trial V}
    (hGrid : IsTrialGrid p.law p.levels) (q : Icc (0 : ℝ) 1) (hAtom : 0 < atom p.law q) :
    (q : ℝ) ∈ p.levels := by
  by_contra hq
  have hNull : (p.law : Measure _) {q} = 0 := by
    have hAvoid : ∀ᵐ r ∂(p.law : Measure _), r ∉ ({q} : Set (Icc (0 : ℝ) 1)) := by
      filter_upwards [hGrid.2.2.2] with r hr
      exact fun hrq ↦ hq ((mem_singleton_iff.mp hrq) ▸ hr)
    simpa using ae_iff.mp hAvoid
  simp [atom, hNull] at hAtom

private theorem continuousOn_meanOverlap (hKernel : GridKernel) (hCovariance : GridCovariance)
    {V : Type} [Fintype V] {p : Trial V} (hp : p.Valid) :
    ContinuousOn p.meanOverlap (Icc 0 1) := by
  obtain ⟨_, _, _, _, hAC, _⟩ := hCovariance hKernel V p hp
  simpa only [uIcc_of_le zero_le_one] using hAC.continuousOn

theorem assembly
    (hMix : GridMixture)
    (hIntegrate : GridCellIntegration)
    (hHistory : InitialHistoryFormula)
    (hBoundedTransition : BoundedTransitionTest)
    (hHistoryLaw : HistoryLawExpectation)
    (hTower : HistoryTower)
    (hRegular : MassDirectionRegularity)
    (hTime : MassDirectionTimeDerivative)
    (hGradient : MassDirectionGradientDerivative)
    (hLaplacian : MassDirectionLaplacianDerivative)
    (hGenerator : LinearizedCellGenerator)
    (hGradEnergy : ConditionalGradientEnergy)
    (hTransport : ConditionalMassVariation)
    (hInitialVariation : AveragedInitialVariation)
    (hAverageVariation : AverageConditionalVariation)
    (hPenalty : MassPenaltyDerivative)
    (hPairing : CdfTailPairing)
    (hCompact : GridLawsCompact)
    (hEnergyBound : EnergyMixtureBound)
    (hEnergyContinuous : FixedGridEnergyContinuous)
    (hSupport : SupportTailOptimal)
    (hNeighbors : UniformGridNeighbors)
    (hSigns : NeighborIntegralSigns)
    (hHalf : HalfMeshFromNeighborSigns)
    (hArea : CellOverlapArea)
    (hTriangle : ForwardTriangleBound)
    (hSquare : HessianSquareBound)
    (hHessianTests : HessianTestBounds)
    (hOrder : ConditionalHessianOrder)
    (hExp : IntegralExponentialComparison)
    (hHessianLower : CellConditionalHessianLower)
    (hTrace : TraceSquareMonotone)
    (hJensen : HessianSquareJensen)
    (hConditionalTrace : ConditionalTraceSquareLower)
    (hSlope : CellCurvatureLower)
    (hForward : ForwardCurvatureFromArea)
    (hTerminal : TerminalCurvature) :
    SpinGlass.BP.GRID0.GridStationarity := by
  intro hKernel hCovariance
  have hZero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hVariation (V : Type) [Fintype V] (p : Trial V) (hp : p.Valid)
      (η : OrderParameter) (hη : IsTrialGrid η p.levels) : HasTrialEnergyVariation p η := by
    have hCont := continuousOn_meanOverlap hKernel hCovariance hp
    obtain ⟨hSourceMeas, hSourceCont, hSourceBound⟩ :=
      hGradEnergy hKernel hCovariance hBoundedTransition V p hp 0 hZero
    have hLinear := hGenerator hKernel hMix hTime hGradient hLaplacian V p hp η hη
    have hSource (b : Bond V → ℝ) (x : V → ℝ) :=
      (hTransport hKernel hIntegrate hRegular V p hp η hη hLinear 0 hZero b x (hSourceCont b x)).2.derivWithin
        (uniqueDiffOn_Icc_zero_one _ hZero)
    obtain ⟨hOverlapInt, hAverage⟩ :=
      hAverageVariation hKernel hCovariance hHistory V p hp η hη hSourceMeas hSourceBound hSource
    obtain ⟨hPenaltyInt, hPenaltyDeriv⟩ := hPenalty hMix p.law η p.levels hp.2.2 hη
    have hPotentialDeriv := hInitialVariation hKernel hMix hRegular hHistory V p hp η hη
    have hEnergyDeriv := (hPotentialDeriv.sub (hPenaltyDeriv.const_mul (p.variances.2.1 / 2))).congr_of_mem
      (fun θ _ ↦ energy_eq_initial_sub_penalty hHistory hp (p' := mixtureTrial p η θ) rfl rfl) hZero
    rw [hAverage, ← mul_sub, ← intervalIntegral.integral_sub hOverlapInt hPenaltyInt] at hEnergyDeriv
    have hTail := (hPairing (fun r ↦ p.meanOverlap r - r) (hCont.sub continuousOn_id) p.law η).2.2
    exact ⟨by simpa only [mul_sub] using hOverlapInt.sub hPenaltyInt,
      by simpa only [mul_sub] using hEnergyDeriv, congrArg ((p.variances.2.1 / 2) * ·) hTail⟩
  have hNeighborSigns (V : Type) [Fintype V] (p : Trial V) (hp : p.Valid)
      (n : ℕ) (hLevels : p.levels = scalarTrialNodes n) (hc : 0 < p.variances.2.1)
      (hMin : p.minimizes) (q : Icc (0 : ℝ) 1) (hAtom : 0 < atom p.law q) :
      NeighborSigns p.meanOverlap q (1 / ((n : ℝ) + 1)) := by
    have hCont := continuousOn_meanOverlap hKernel hCovariance hp
    obtain ⟨hNext, hPrev⟩ := hNeighbors V p n hLevels q (positive_atom_mem_levels hp.2.2 q hAtom)
    exact hSigns V p q _ hCont hNext hPrev (hSupport hMix V p hp hc hMin hCont (hVariation V p hp) q hAtom)
  have hHalfBound (V : Type) [Fintype V] (p : Trial V) (hp : p.Valid)
      (n : ℕ) (hLevels : p.levels = scalarTrialNodes n) (hc : 0 < p.variances.2.1)
      (hMin : p.minimizes) (q : Icc (0 : ℝ) 1) (hAtom : 0 < atom p.law q) :
      |p.meanOverlap q - q| ≤ (1 / ((n : ℝ) + 1)) / 2 := by
    obtain ⟨_, hOverlap, _, hMono, _⟩ := hCovariance hKernel V p hp
    exact hHalf p.meanOverlap q _ q.property (by positivity)
      (continuousOn_meanOverlap hKernel hCovariance hp) hMono (fun r hr ↦ (hOverlap r hr).2)
      (hNeighborSigns V p hp n hLevels hc hMin q hAtom)
  refine ⟨?_, ?_, hVariation, ?_⟩
  · intro V _ hN M c γ hM hc hγ ν k hk
    cases k with
    | zero => omega
    | succ n =>
      dsimp only
      intro hMin q hAtom
      let levels := (List.range (n.succ + 1)).map (fun j ↦ (j : ℝ) / n.succ)
      have hLevels : levels = scalarTrialNodes n := by
        change List.map (fun j : ℝ ↦ j / (n.succ : ℝ))
          ((List.range (n.succ + 1)).flatMap (fun j : ℕ ↦ [(j : ℝ)])) = _
        rw [← List.map_eq_flatMap, List.map_map]
        simp only [scalarTrialNodes, Nat.cast_succ, Function.comp_def]
      let p : Trial V := ⟨(M, c, γ), ν, scalarTrialNodes n⟩
      change IsFiniteGridMinimizer M c γ ν levels at hMin
      have hpMin : p.minimizes := by
        change IsFiniteGridMinimizer M c γ ν (scalarTrialNodes n)
        exact hLevels ▸ hMin
      have hp : p.Valid := ⟨hN, ⟨hM, hc.le, hγ⟩, hpMin.1⟩
      have hBound := hHalfBound V p hp n rfl hc hpMin q hAtom
      rw [div_div, mul_comm ((n : ℝ) + 1) 2] at hBound
      change |gridOverlapMean M c γ ν levels q - q| ≤ 1 / (2 * (n.succ : ℝ))
      rw [hLevels, Nat.cast_succ]
      exact hBound
  · intro V _ v levels hN hv hGrid
    obtain ⟨hGridCompact, hGridNonempty⟩ := hCompact levels hGrid
    have hCdf := hEnergyContinuous V v levels hGrid (fun ν η hν hη ↦ by
      let p : Trial V := ⟨v, ν, levels⟩
      have hp : p.Valid := ⟨hN, hv, hν⟩
      refine hEnergyBound hKernel hCovariance hMix V p hp (fun p' hp' _ hLevels η' hη' ↦ ?_) η hη
      exact hVariation V p' hp' η' (by simpa only [hLevels] using hη'))
    obtain ⟨ν, hν, hMin⟩ := hGridCompact.exists_isMinOn hGridNonempty hCdf
    have hLeast : IsLeast ((fun η ↦ (Trial.mk v η levels).energy) '' {η | IsTrialGrid η levels})
        (Trial.mk v ν levels).energy := by
      refine ⟨⟨ν, hν, rfl⟩, ?_⟩
      rintro _ ⟨η, hη, rfl⟩
      exact hMin hη
    exact ⟨ν, ⟨hν, fun η hη ↦ hMin hη⟩, hLeast.csInf_eq.symm⟩
  · intro V _ p hp n hLevels hc hSize hMin q hAtom
    let δ := 1 / ((n : ℝ) + 1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hRate : p.variances.2.1 * (Fintype.card V : ℝ) * δ ≤ 1 := by
      dsimp [δ]
      rw [mul_one_div]
      exact (div_le_one (by positivity)).mpr hSize
    by_cases hq : (q : ℝ) = 1
    · have hHalfAtOne := hHalfBound V p hp n hLevels hc hMin q hAtom
      rw [hq] at hHalfAtOne
      have hAtOne := hTerminal hKernel hCovariance hSquare hHessianTests hHistory hHistoryLaw V p hp δ hδ.le hRate hHalfAtOne
      rw [hq]
      exact hAtOne.trans (by linarith [Real.add_one_le_exp (2 : ℝ)])
    · have hq' : (q : ℝ) < 1 := lt_of_le_of_ne q.property.2 hq
      obtain ⟨hNext, hPrev⟩ := hNeighbors V p n hLevels q (positive_atom_mem_levels hp.2.2 q hAtom)
      have hCell : p.IsCell q ((q : ℝ) + δ) := (hNext hq').2
      obtain ⟨_, hOverlap, hSlopeCont, hMono, _, _, hCellDeriv, _⟩ := hCovariance hKernel V p hp
      have hSignsAt := hNeighborSigns V p hp n hLevels hc hMin q hAtom
      have hAreaBound := hTriangle hArea p.meanOverlap p.overlapSlope q δ ⟨q.property.1, hq'⟩ hδ
        (hOverlap 0 hZero).2.1 hSlopeCont hMono hSignsAt
        (fun r hr ↦ (hCellDeriv _ _ hCell r hr).1)
        (fun hq0 r hr ↦ (hCellDeriv _ _ (hPrev hq0).2 r hr).1)
      have hHessian := hHessianLower hCovariance hKernel hExp V p hp q (q + δ) hCell (fun r hr ↦
        hOrder hKernel hCovariance hSquare hHessianTests V p hp q q.property r ⟨hr.1, hr.2.trans hCell.2.2.1⟩)
      have hTraceLower :=
        hConditionalTrace hKernel hCovariance hSquare hTrace hJensen hHessianTests V p hp q (q + δ) hCell hHessian
      obtain ⟨hSlopeNonneg, hSlopeLower⟩ :=
        hSlope hKernel hCovariance hSquare hHessianTests hBoundedTransition hHistory hHistoryLaw hTower
          V p hp q (q + δ) hCell hTraceLower
      exact hForward p.overlapSlope q δ (p.variances.2.1 * Fintype.card V) hδ (by positivity) hRate hSlopeNonneg
        (hSlopeCont.mono fun _ hr ↦ ⟨q.property.1.trans hr.1, hr.2.trans hCell.2.2.1⟩) hSlopeLower hAreaBound

end SpinGlass.BP.GS
