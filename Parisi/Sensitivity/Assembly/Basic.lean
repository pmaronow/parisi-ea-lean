module
public import Parisi.Sensitivity.Statements.Basic

@[expose] public section
namespace Parisi
open Contracts

theorem sensSlice_of_steps
    (hSliceStep : SensSliceStepStatement)
    (hRefresh : SensRefreshStatement) :
    SensSliceStatement :=
  hSliceStep hRefresh

theorem sensMagRegular_of_steps
    (hMagRegularStep : SensMagRegularStepStatement)
    (hSigns : SensSignsStatement)
    (hWeights : SensWeightsStatement)
    (hMoments : SensMomentsStatement) :
    SensMagRegularStatement :=
  hMagRegularStep hSigns hWeights hMoments

theorem sensMagDiff_of_steps
    (hMagDiffStep : SensMagDiffStepStatement)
    (hAxis : SensAxisStatement)
    (hQuotient : SensQuotientStatement)
    (hSigns : SensSignsStatement)
    (hWeights : SensWeightsStatement) :
    SensMagDiffStatement :=
  hMagDiffStep hAxis hQuotient hSigns hWeights

theorem sensIBP_of_steps
    (hIBPStep : SensIBPStepStatement)
    (hSlice : SensSliceStatement)
    (hMagRegular : SensMagRegularStatement)
    (hMagDiff : SensMagDiffStatement)
    (hScalar : SensScalarStatement)
    (hGaussian : GaussianStatement) :
    SensIBPStatement :=
  hIBPStep hSlice hMagRegular hMagDiff hScalar hGaussian

theorem sensLinearIBP_of_steps
    (hLinearIBPStep : SensLinearIBPStepStatement)
    (hMagRegular : SensMagRegularStatement)
    (hIBP : SensIBPStatement) :
    SensLinearIBPStatement :=
  hLinearIBPStep hMagRegular hIBP

theorem sensSiteIntegrable_of_steps
    (hSiteIntegrableStep : SensSiteIntegrableStepStatement)
    (hMoments : SensMomentsStatement)
    (hMagRegular : SensMagRegularStatement)
    (hOddBound : SensOddBoundStatement) :
    SensSiteIntegrableStatement :=
  hSiteIntegrableStep hMoments hMagRegular hOddBound

theorem sensExpandField_of_steps
    (hExpandFieldStep : SensExpandFieldStepStatement)
    (hExpandPoint : SensExpandPointStatement)
    (hFiniteLaw : SensFiniteLawStatement)
    (hSpinKernel : SpinKernelStatement)
    (hSiteIntegrable : SensSiteIntegrableStatement) :
    SensExpandFieldStatement :=
  hExpandFieldStep hExpandPoint hFiniteLaw hSpinKernel hSiteIntegrable

end Parisi
