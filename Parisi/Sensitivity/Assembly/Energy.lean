module
public import Parisi.Sensitivity.Statements.Energy

@[expose] public section
namespace Parisi
open Contracts

theorem sensMovingDiff_of_steps
    (hMovingDiffStep : SensMovingDiffStepStatement)
    (hFixedDiff : SensFixedDiffStatement)
    (hLinearTest : SensLinearTestStatement)
    (hLinearIBP : SensLinearIBPStatement)
    (hAffine : SensAffineStatement) :
    SensMovingDiffStatement :=
  hMovingDiffStep hFixedDiff hLinearTest hLinearIBP hAffine

theorem sensExplicit_of_steps
    (hExplicitStep : SensExplicitStepStatement)
    (hMagRegular : SensMagRegularStatement)
    (hLinearIBP : SensLinearIBPStatement) :
    SensExplicitStatement :=
  hExplicitStep hMagRegular hLinearIBP

theorem sensMovingBound_of_steps
    (hMovingDiff : SensMovingDiffStatement)
    (hSegment : SensSegmentStatement)
    (hMoveScale : SensMoveScaleStatement)
    (hCS : SensCSStatement)
    (hLinearTest : SensLinearTestStatement)
    (hExplicit : SensExplicitStatement) :
    SensMovingBoundStatement :=
  by
  intro V _ _ a d M hd hM
  apply hSegment _ _ _ (hMovingDiff V a d hd)
  intro s hs
  exact hMoveScale _ _ _ _ _ (hM s hs)
    (hCS V (sensLine a d s) _ _ _ _ (hLinearTest V (sensBonds (sensLine a d s)))
      (hLinearTest V d))
    (hExplicit V (sensLine a d s) d hd)

theorem sensRealized_of_steps
    (hRealizedStep : SensRealizedStepStatement)
    (hSigns : SensSignsStatement)
    (hFiniteLaw : SensFiniteLawStatement)
    (hLawSq : SensLawSqStatement)
    (hSpinKernel : SpinKernelStatement) :
    SensRealizedStatement :=
  hRealizedStep hSigns hFiniteLaw hLawSq hSpinKernel

theorem sensDouble_of_steps
    (hDoubleStep : SensDoubleStepStatement)
    (hMultiplicity : SensMultiplicityStatement) :
    SensDoubleStatement :=
  hDoubleStep hMultiplicity

theorem sensNormEnd_of_steps
    (hNormEndStep : SensNormEndStepStatement)
    (hDouble : SensDoubleStatement)
    (hEdgeValue : SensEdgeValueStatement) :
    SensNormEndStatement :=
  hNormEndStep hDouble hEdgeValue

theorem sensEnergySum_of_steps
    (hEnergySumStep : SensEnergySumStepStatement)
    (hDouble : SensDoubleStatement)
    (hEdgeValue : SensEdgeValueStatement)
    (hEdgeQ : SensEdgeQStatement)
    (hRealized : SensRealizedStatement)
    (hLinearIBP : SensLinearIBPStatement) :
    SensEnergySumStatement :=
  hEnergySumStep hDouble hEdgeValue hEdgeQ hRealized hLinearIBP

theorem sensEnergyEnd_of_steps
    (hEnergyEndStep : SensEnergyEndStepStatement)
    (hEnergySum : SensEnergySumStatement)
    (hProfile : ProfileStatement) :
    SensEnergyEndStatement :=
  hEnergyEndStep hEnergySum hProfile

theorem sensEnergy_of_steps
    (hNormEnd : SensNormEndStatement)
    (hNormSegment : SensNormSegmentStatement)
    (hMovingBound : SensMovingBoundStatement)
    (hEnergyEnd : SensEnergyEndStatement)
    (hDelta : SensDeltaStatement)
    (hEnergyScale : SensEnergyScaleStatement) :
    SensEnergyStatement :=
  by
  intro p V _ _ _ C K K' hv hv' hr hr'
  have hm := hNormSegment V _ _ _ (hNormEnd p V C K hv hr) (hNormEnd p V C K' hv' hr')
  have hd : ∀ i, sensDelta p K K' (Sum.inl i) = 0 := fun _ => sub_self _
  have h := hMovingBound V (amplitudes p K) (sensDelta p K K') _ hd hm
  obtain ⟨h0, h1, hD, hpos⟩ := hDelta p V K K'
  rw [h0, h1, hD, hEnergyEnd p V C K hv hr, hEnergyEnd p V C K' hv' hr'] at h
  exact hEnergyScale _ _ _ _ _ _ (Nat.cast_pos.mpr Fintype.card_pos) p.ht C.property hpos h

end Parisi
