module
public import Parisi.Sensitivity.Statements.Path
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace Parisi
open Contracts

theorem sensGaugeSize_of_steps
    (hGaugeSizeStep : SensGaugeSizeStepStatement)
    (hSigns : SensSignsStatement) :
    SensGaugeSizeStatement :=
  hGaugeSizeStep hSigns

theorem sensAvgRegular_of_steps
    (hAvgRegularStep : SensAvgRegularStepStatement)
    (hWeights : SensWeightsStatement)
    (hGaugeSize : SensGaugeSizeStatement)
    (hMoments : SensMomentsStatement) :
    SensAvgRegularStatement :=
  hAvgRegularStep hWeights hGaugeSize hMoments

theorem sensCovRegular_of_steps
    (hCovRegularStep : SensCovRegularStepStatement)
    (hWeights : SensWeightsStatement)
    (hGaugeSize : SensGaugeSizeStatement)
    (hMoments : SensMomentsStatement)
    (hAvgRegular : SensAvgRegularStatement) :
    SensCovRegularStatement :=
  hCovRegularStep hWeights hGaugeSize hMoments hAvgRegular

theorem sensGaugeBounded_of_steps
    (hGaugeBoundedStep : SensGaugeBoundedStepStatement)
    (hGauge : GaugeStatement) :
    SensGaugeBoundedStatement :=
  hGaugeBoundedStep hGauge

theorem sensTruncate_of_steps
    (hTruncateStep : SensTruncateStepStatement)
    (hGaugeBounded : SensGaugeBoundedStatement)
    (hWeights : SensWeightsStatement) :
    SensTruncateStatement :=
  hTruncateStep hGaugeBounded hWeights

theorem sensGaugeMoments_of_steps
    (hGaugeMomentsStep : SensGaugeMomentsStepStatement)
    (hTruncate : SensTruncateStatement)
    (hGaugeSize : SensGaugeSizeStatement)
    (hMoments : SensMomentsStatement) :
    SensGaugeMomentsStatement :=
  hGaugeMomentsStep hTruncate hGaugeSize hMoments

theorem sensVariance_of_steps
    (hTotalVariance : SensTotalVarianceStatement)
    (hAvgRegular : SensAvgRegularStatement)
    (hCovRegular : SensCovRegularStatement)
    (hGaugeMoments : SensGaugeMomentsStatement)
    (hGauge : GaugeStatement)
    (hBrascamp : BrascampStatement) :
    SensVarianceStatement :=
  by
  intro V _ _ a L f hf
  obtain ⟨P, hP, hStrong⟩ := (hGauge V a).2.2.1
  obtain ⟨hint, hbound⟩ := (hBrascamp (Features V) P 1 zero_lt_one hStrong).2 L f hf.1 hf.2.2.2
  rw [one_mul] at hbound
  exact (hTotalVariance hAvgRegular hCovRegular hGaugeMoments V a P hP L f hf hint).trans hbound

theorem sensCS_of_steps
    (hCSStep : SensCSStepStatement)
    (hWeights : SensWeightsStatement)
    (hCovPositive : SensCovPositiveStatement)
    (hCovRegular : SensCovRegularStatement)
    (hVariance : SensVarianceStatement) :
    SensCSStatement :=
  hCSStep hWeights hCovPositive hCovRegular hVariance

theorem sensFixedPointDiff_of_steps
    (hFixedPointDiffStep : SensFixedPointDiffStepStatement)
    (hQuotient : SensQuotientStatement) :
    SensFixedPointDiffStatement :=
  hFixedPointDiffStep hQuotient

theorem sensFixedDiff_of_steps
    (hFixedDiffStep : SensFixedDiffStepStatement)
    (hFixedPointDiff : SensFixedPointDiffStatement)
    (hMoments : SensMomentsStatement)
    (hLinearTest : SensLinearTestStatement)
    (hAvgRegular : SensAvgRegularStatement)
    (hCovRegular : SensCovRegularStatement) :
    SensFixedDiffStatement :=
  hFixedDiffStep hFixedPointDiff hMoments hLinearTest hAvgRegular hCovRegular

theorem sensFixedBound_of_steps
    (hFixedDiff : SensFixedDiffStatement)
    (hCS : SensCSStatement)
    (hSegment : SensSegmentStatement)
    (hLinearTest : SensLinearTestStatement) :
    SensFixedBoundStatement :=
  by
  intro V _ _ a d L f hf
  apply hSegment _ _ _ (hFixedDiff V a d L f hf)
  intro s _
  exact hCS V (sensLine a d s) L _ f (Local.lin d) hf (hLinearTest V d)

theorem sensField_of_steps
    (hExpandField : SensExpandFieldStatement)
    (hFieldTest : SensFieldTestStatement)
    (hOddBound : SensOddBoundStatement)
    (hFixedBound : SensFixedBoundStatement)
    (hDelta : SensDeltaStatement)
    (hFieldScale : SensFieldScaleStatement) :
    SensFieldStatement :=
  by
  intro p V _ _ _ K K' ψ ho hl
  have hψ : SensOdd ψ := ⟨ho, hl⟩
  have h := hFixedBound V (amplitudes p K) (sensDelta p K K') _ _
    (hFieldTest hOddBound p V ψ hψ)
  obtain ⟨h0, h1, hD, hpos⟩ := hDelta p V K K'
  rw [h0, h1, hD] at h
  rw [(hExpandField p V K' ψ hψ).2, (hExpandField p V K ψ hψ).2]
  exact hFieldScale _ _ _ _ _ (Nat.cast_pos.mpr Fintype.card_pos) p.hγ hpos h

theorem sensSegment : SensSegmentStatement := by
  intro F R B hR hB
  rw [← Real.norm_eq_abs]
  apply norm_image_sub_le_of_norm_deriv_le_segment_01' (f' := R)
  · exact fun s _ => (hR s).hasDerivWithinAt
  · intro s hs
    rw [Real.norm_eq_abs]
    exact hB s ⟨hs.1, hs.2.le⟩

end Parisi
