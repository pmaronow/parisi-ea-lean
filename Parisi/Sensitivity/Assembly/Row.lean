module
public import Parisi.Sensitivity.Statements.Row

@[expose] public section
namespace Parisi
open Contracts

theorem sensIdentity_of_steps
    (hIdentityStep : SensIdentityStepStatement)
    (hExpandField : SensExpandFieldStatement)
    (hIBP : SensIBPStatement) :
    SensIdentityStatement :=
  hIdentityStep hExpandField hIBP

theorem sensReplicaSum_of_steps
    (hReplicaSumStep : SensReplicaSumStepStatement)
    (hReplicaSite : SensReplicaSiteStatement)
    (hReplicas : ReplicasStatement)
    (hLawSq : SensLawSqStatement)
    (hSigns : SensSignsStatement) :
    SensReplicaSumStatement :=
  hReplicaSumStep hReplicaSite hReplicas hLawSq hSigns

theorem sensRowSum_of_steps
    (hRowSumStep : SensRowSumStepStatement)
    (hReplicaSum : SensReplicaSumStatement)
    (hRealized : SensRealizedStatement) :
    SensRowSumStatement :=
  hRowSumStep hReplicaSum hRealized

theorem sensRow_of_steps
    (hIdentity : SensIdentityStatement)
    (hRowSum : SensRowSumStatement)
    (hDeviation : SensDeviationStatement)
    (hMagRegular : SensMagRegularStatement) :
    SensRowStatement :=
  by
  intro p V _ _ _ K hv
  rw [hIdentity p V K, hRowSum p V K hv]
  exact hDeviation V K _ (fun i => (hMagRegular V (amplitudes p K) (Sum.inl i)).2.2.2.2)

end Parisi
