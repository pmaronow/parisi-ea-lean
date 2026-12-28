module
public import Parisi.Sensitivity.Statements.Site

@[expose] public section
namespace Parisi
open Contracts

theorem sensColumnSum_of_steps
    (hColumnSumStep : SensColumnSumStepStatement)
    (hColumns : SensColumnsStatement) :
    SensColumnSumStatement :=
  hColumnSumStep hColumns

theorem sensProjection_of_steps
    (hProjectionStep : SensProjectionStepStatement)
    (hColumns : SensColumnsStatement)
    (hRestrict : SensRestrictStatement) :
    SensProjectionStatement :=
  hProjectionStep hColumns hRestrict

theorem sensPinEnergy_of_steps
    (hPinEnergyStep : SensPinEnergyStepStatement)
    (hColumnSum : SensColumnSumStatement) :
    SensPinEnergyStatement :=
  hPinEnergyStep hColumnSum

theorem sensRatio_of_steps
    (hRatioStep : SensRatioStepStatement)
    (hPinEnergy : SensPinEnergyStatement)
    (hSplitPartition : SensSplitPartitionStatement)
    (hFiniteLaw : SensFiniteLawStatement)
    (hSpinKernel : SpinKernelStatement) :
    SensRatioStatement :=
  hRatioStep hPinEnergy hSplitPartition hFiniteLaw hSpinKernel

theorem sensPinDiff_of_steps
    (hPinDiffStep : SensPinDiffStepStatement)
    (hAxis : SensAxisStatement)
    (hSpinKernel : SpinKernelStatement) :
    SensPinDiffStatement :=
  hPinDiffStep hAxis hSpinKernel

theorem sensLogIntegrable_of_steps
    (hLogIntegrableStep : SensLogIntegrableStepStatement)
    (hPinDiff : SensPinDiffStatement)
    (hMagRegular : SensMagRegularStatement)
    (hMoments : SensMomentsStatement)
    (hSpinKernel : SpinKernelStatement) :
    SensLogIntegrableStatement :=
  hLogIntegrableStep hPinDiff hMagRegular hMoments hSpinKernel

theorem sensLogFormula_of_steps
    (hProjection : SensProjectionStatement)
    (hRatio : SensRatioStatement)
    (hRatioMeas : SensRatioMeasStatement)
    (hFiniteLaw : SensFiniteLawStatement)
    (hSpinKernel : SpinKernelStatement)
    (hLogIntegrable : SensLogIntegrableStatement)
    (hFubini : SensFubiniStatement) :
    SensLogFormulaStatement :=
  by
  intro p V _ _ K hv i h
  obtain ⟨hg, hk⟩ := hRatioMeas hFiniteLaw hSpinKernel p V K i h
  have hdel := (hSpinKernel.2.2.1 (Local.Outside i) p (cavityProfile K i)).2.1
  exact (hFubini _ _ _ (iid (Features V)) (iid (Features (Local.Outside i)))
    (iid (Local.Outside i)) (sensProject i) (sensLog p K i h) (sensDeletedLog p K i)
    (sensRatio p K i h) (hProjection V i) hk hg (hLogIntegrable p V K i h).2 hdel
    (hRatio p V K hv i h)).2

theorem sensResponse_of_steps
    (hResponseStep : SensResponseStepStatement)
    (hLogFormula : SensLogFormulaStatement)
    (hPinDiff : SensPinDiffStatement)
    (hMagRegular : SensMagRegularStatement)
    (hLogIntegrable : SensLogIntegrableStatement) :
    SensResponseStatement :=
  hResponseStep hLogFormula hPinDiff hMagRegular hLogIntegrable

theorem sensResponseInt_of_steps
    (hResponseIntStep : SensResponseIntStepStatement)
    (hMagRegular : SensMagRegularStatement)
    (hResponseMeas : SensResponseMeasStatement)
    (hOddBound : SensOddBoundStatement) :
    SensResponseIntStatement :=
  hResponseIntStep hMagRegular hResponseMeas hOddBound

theorem sensRecombine_of_steps
    (hRecombineStep : SensRecombineStepStatement)
    (hRefresh : SensRefreshStatement)
    (hSiteIntegrable : SensSiteIntegrableStatement)
    (hFieldLaw : SensFieldLawStatement)
    (hMagRegular : SensMagRegularStatement)
    (hResponseMeas : SensResponseMeasStatement)
    (hOddBound : SensOddBoundStatement) :
    SensRecombineStatement :=
  hRecombineStep hRefresh hSiteIntegrable hFieldLaw hMagRegular hResponseMeas hOddBound

theorem sensSite_of_steps
    (hExpandField : SensExpandFieldStatement)
    (hMeanResponse : SensMeanResponseStatement)
    (hResponse : SensResponseStatement)
    (hResponseInt : SensResponseIntStatement)
    (hRecombine : SensRecombineStatement) :
    SensSiteStatement :=
  by
  intro p V _ _ _ K hv ψ ho hl
  have hψ : SensOdd ψ := ⟨ho, hl⟩
  rw [(hExpandField p V K ψ hψ).1, hMeanResponse hResponse hResponseInt p V K hv ψ hψ]
  exact congrArg mean (funext (hRecombine p V K ψ hψ))

end Parisi
