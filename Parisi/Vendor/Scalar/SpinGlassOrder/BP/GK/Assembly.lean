-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.BP.GK

open MeasureTheory Set
open scoped Classical NNReal

private theorem startTail_eq_levels {V : Type} (p : GRID0.Trial V)
    (hgrid : IsTrialGrid p.law p.levels) : 0 :: p.tailAt 0 = p.levels := by
  obtain ⟨tail, htail⟩ := List.head?_eq_some_iff.mp hgrid.1
  have hlt : (0 :: tail).Pairwise ((· < ·) : ℝ → ℝ → Prop) := htail ▸ hgrid.2.2.1
  have hfilter : tail.filter (fun r : ℝ ↦ decide (0 < r)) = tail :=
    List.filter_eq_self.mpr fun r hr ↦ decide_eq_true ((List.pairwise_cons.mp hlt).1 r hr)
  unfold GRID0.Trial.tailAt
  rw [htail, List.filter_cons]
  simp only [lt_self_iff_false, decide_false, Bool.false_eq_true, ↓reduceIte, hfilter]

theorem assembly
    (hMoment : GaussianExponentialMoment)
    (hConvolution : GaussianTranslationConvolution)
    (hAmplitude : HeatAmplitudeDerivative)
    (hIBP : HeatCoordinateIBP)
    (hHeatVariance : HeatVarianceDerivative)
    (hRelativeDerivative : RelativeIntegralDerivative)
    (hRelativeTaylor : RelativeTaylorIntegral)
    (hProductDerivative : ProductDerivative)
    (hJetClosure : FieldJetClosure)
    (hHeatSlices : HeatAverageSlices)
    (hHeatSmooth : HeatAverageSmooth)
    (hCenteredGrowth : CenteredMomentGrowth)
    (hCenteredIdentity : CenteredTiltIdentity)
    (hTiltSmooth : HeatTiltSmooth)
    (hTerminalDerivatives : TerminalPositiveDerivatives)
    (hTerminalLipschitz : TerminalLipschitz)
    (hTiltContraction : HeatTiltContraction)
    (hRecursionLipschitz : RecursionLipschitz)
    (hSameTiltValue : SameTiltValueComposition)
    (hStepKernel : TiltedStepKernel)
    (hAlongKernel : TransitionAlongKernel)
    (hAlongSplit : TransitionAlongSplit)
    (hSameTiltKernel : SameTiltKernelComposition)
    (hStepInsertion : GridStepInsertion)
    (hRefinementInduction : OrderedRefinementInduction)
    (hRefineValid : RefineValid)
    (hCDF : GridCDFConstant)
    (hPotentialRefinement : PotentialRefinement)
    (hTransitionRefinement : TransitionRefinement)
    (hTransitionComposition : TransitionComposition)
    (hCellPotential : CellPotentialFormula)
    (hFixedGridSmooth : FixedGridMixtureSmooth)
    (hCellMixedSmooth : CellMixedSmooth)
    (hSpatialContinuity : SpatialJetContinuity)
    (hMixtureSupport : MixtureGridSupport)
    (hPathBlocks : PathRawBlocks)
    (hPathEvaluation : PathRawEvaluation)
    (hRecordedBounds : RecordedPathBounds)
    (hRowIntegration : RecordedGaussianIntegration)
    (hPathRepresentation : PathRepresentation)
    (hRecordedInsertion : RecordedPathInsertion)
    (hObservationRefinement : ObservationRefinement)
    (hKernelExpectations : TrialExpectationsAsKernels)
    (hTwoCuts : RecordedPathTwoCuts)
    (hTwoObservation : TwoObservationFormula)
    (hRecursionContinuity : RecursionVarianceContinuity)
    (hEnergy : EnergyAndIntegrability)
    (hStepContinuous : TiltedStepContinuous)
    (hHistoryContinuous : HistoryVarianceContinuity)
    (hContinuationContinuous : ContinuationProbabilityContinuity)
    (hReplicaContinuous : ReplicaVarianceContinuity)
    (hSpatialHeat : HeatSpatialLaplacian)
    (hBackward : BackwardCellEquation)
    (hMovingHeat : MovingHeatDerivative)
    (hGeneratorProduct : GeneratorProductRule)
    (hForwardCell : CellTransitionDerivative)
    (hForward : TransitionDerivative) : SpinGlass.BP.GRID0.GridKernel := by
  classical
  have heat := hHeatVariance hMoment hAmplitude hIBP
  have tiltSmooth := hTiltSmooth hMoment hRelativeDerivative hRelativeTaylor hProductDerivative
    hJetClosure hHeatSlices hHeatSmooth hCenteredGrowth hCenteredIdentity heat
  have lipschitz := hRecursionLipschitz hMoment hTerminalLipschitz hTiltContraction
  have step := hStepKernel hMoment lipschitz
  refine ⟨?_, ?_, ?_⟩
  · intro V _ b c _ ν q r _ tail _ x
    have stepAt := (step V c ν q r tail).2 (b, x)
    have hMass : GRID0.tiltedStepLaw b c ν q r tail x univ = 1 := stepAt.1.measure_univ
    simpa [integral_const, measureReal_def, hMass] using
      (stepAt.2 (fun _ ↦ (1 : ℝ)) measurable_const ⟨1, by simp⟩).2
  · intro V _ f hf hg x ρ hρ
    exact heat V f ⟨hf, hg⟩ x ρ hρ
  intro V _ p hp
  have hc := hp.2.1.2.1
  have along (tail levels : List ℝ) :=
    hAlongKernel V p.variances.2.1 p.law (step V p.variances.2.1 p.law) tail levels
  have alongMeasurable (tail levels : List ℝ) := (along tail levels).1
  have kernel (q r : ℝ) := along (p.tailAt r) (p.segment q r)
  have insertion (p' : GRID0.Trial V) (hp' : p'.Valid) :=
    hStepInsertion hMoment hConvolution hTiltContraction hSameTiltValue hSameTiltKernel
      V p'.variances.2.1 p'.law hp'.2.1.2.1 (lipschitz V p'.variances.2.1 p'.law)
  have potentialRefinement (p' : GRID0.Trial V) (hp' : p'.Valid) :=
    hPotentialRefinement hRefinementInduction hCDF V p' hp' (insertion p' hp')
  have potentialCell (p' : GRID0.Trial V) (hp' : p'.Valid) :=
    hCellPotential hCDF hRefineValid V p' hp' (potentialRefinement p' hp')
  have transitionRefinement := hTransitionRefinement hRefinementInduction hCDF hAlongSplit
    V p hp (insertion p hp) alongMeasurable
  have composition := hTransitionComposition hRefineValid hAlongSplit V p hp
    transitionRefinement alongMeasurable
  have path (p' : GRID0.Trial V) (hp' : p'.Valid) := by
    have hne : p'.levels ≠ [] := by
      intro hnil
      simpa [hnil] using hp'.2.2.1
    exact hPathRepresentation hPathBlocks hPathEvaluation V p' hp'
      (hRowIntegration hRecordedBounds V p'.variances.2.1 p'.law
        (step V p'.variances.2.1 p'.law) p'.levels hne) (step V p'.variances.2.1 p'.law)
  have pathsOfLevels (levels : List ℝ) (hgrid : IsTrialGrid p.law levels) :=
    (path ({ p with levels := levels } : GRID0.Trial V) ⟨hp.1, hp.2.1, hgrid⟩).2
  have mixedCell (η : OrderParameter) (hη : IsTrialGrid η p.levels) (l u : ℝ)
      (hcell : p.IsCell l u) : CellMixtureRegularity p η l u := by
    refine hCellMixedSmooth tiltSmooth V p hp
      (fun ν η levels hlevels ↦ hFixedGridSmooth hTerminalDerivatives tiltSmooth
        V p.variances.2.1 ν η levels hc hlevels) η hη l u hcell ?_
    intro θ hθ
    let pθ := ({ p with law := GRID0.mix p.law η θ } : GRID0.Trial V)
    have hValid : pθ.Valid := ⟨hp.1, hp.2.1, hMixtureSupport p.law η p.levels hp.2.2 hη θ hθ⟩
    exact potentialCell pθ hValid l u hcell
  have unmixedCell := mixedCell p.law hp.2.2
  have spatial := hSpatialContinuity V p hp unmixedCell
  have magBound : ∀ q ∈ Icc (0 : ℝ) 1, ∀ b x i, |p.magnetization b q x i| ≤ 1 := by
    intro q _ b x i
    have hlip := (lipschitz V p.variances.2.1 p.law (q :: p.tailAt q)).2 b x i
    simpa only [Real.norm_eq_abs, NNReal.coe_one, GRID0.Trial.magnetization, GRID0.coordinatePartial,
      GRID0.Trial.potential] using norm_deriv_le_of_lipschitz (x₀ := x i) hlip
  have magContinuous (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) (b : Bond V → ℝ) :
      Continuous (p.magnetization b q) := by
    apply continuousOn_univ.mp
    have hslice : ContinuousOn (fun x : V → ℝ ↦ (q, b, x)) univ := by fun_prop
    exact (spatial.comp hslice (fun _ _ ↦ ⟨hq, mem_univ _⟩)).snd.fst
  have backward (l u : ℝ) (hcell : p.IsCell l u) :=
    hBackward hMoment hSpatialHeat heat V p hp l u hcell (potentialCell p hp l u hcell)
      (unmixedCell l u hcell)
  have forward (l u : ℝ) (hcell : p.IsCell l u) :=
    hForwardCell hCDF hMoment hMovingHeat hGeneratorProduct heat V p hp (potentialCell p hp)
      l u hcell (unmixedCell l u hcell) (backward l u hcell)
  have varianceContinuity := hRecursionContinuity hMoment lipschitz V p.law
  have energy := hEnergy hMoment V p hp varianceContinuity
  have stepContinuous := hStepContinuous hMoment V p.law (fun c ↦ lipschitz V c p.law)
    varianceContinuity
  have historyContinuous := hHistoryContinuous V p.law stepContinuous (fun c ↦ step V c p.law)
  have continuationContinuous := hContinuationContinuous V p.law stepContinuous
    (fun c ↦ step V c p.law)
  refine ⟨?_, composition, hRefineValid V p hp, ?_, (path p hp).1, ?_, mixedCell, magBound, spatial,
    backward, ?_, energy.1, energy.2, hReplicaContinuous V p hp historyContinuous continuationContinuous⟩
  · intro q _ r _
    exact ⟨(kernel q r).1, fun b x ↦ (kernel q r).2 (b, x)⟩
  · intro levels hgrid hinclusion
    let p' := ({ p with levels := levels } : GRID0.Trial V)
    have equality := potentialRefinement p hp levels hgrid hinclusion
    refine ⟨?_, equality, transitionRefinement levels hgrid hinclusion, ?_⟩
    · have atZero := equality 0 (left_mem_Icc.mpr zero_le_one)
      have heq (disorder : Disorder V) := atZero (fun e ↦ disorder (.inl e)) (fieldValue disorder)
      have hpot : (fun disorder : Disorder V ↦
          finiteGridValue (fun e ↦ disorder (.inl e)) p.variances.2.1 p.law levels (fieldValue disorder)) =
          (fun disorder : Disorder V ↦
            finiteGridValue (fun e ↦ disorder (.inl e)) p.variances.2.1 p.law p.levels (fieldValue disorder)) := by
        funext disorder
        have hleft := startTail_eq_levels ({ p with levels := levels } : GRID0.Trial V) hgrid
        simpa only [GRID0.Trial.potential, hleft, startTail_eq_levels p hp.2.2]
          using heq disorder
      change p'.energy = p.energy
      unfold GRID0.Trial.energy finiteGridTrial
      rw [hpot]
    · exact hObservationRefinement hRefinementInduction hCDF hRecordedInsertion hRecordedBounds V p hp
        (insertion p hp) (step V p.variances.2.1 p.law) pathsOfLevels levels hgrid hinclusion
  · exact hTwoObservation hRefineValid hKernelExpectations hTwoCuts V p hp transitionRefinement
      pathsOfLevels along
  · exact hForward V p hp (fun q _ r _ ↦ kernel q r) composition magBound magContinuous forward

end SpinGlass.BP.GK
