module
public import Parisi.Quenched.Assembly.Replica
public import Parisi.Quenched.Assembly.Transfer
public import Parisi.Packages.Interface

public section
namespace Parisi

theorem quenched_of_moments (moments : QuenchedMomentsStatement)
    (transfer : QuenchedWeakStatement) (rep : Contracts.ReplicasStatement)
    (weak : Contracts.WeakLawsStatement) : Contracts.QuenchedStatement :=
  fun S _ P k A Λ Q hp hj =>
    (transfer rep weak S P k A Q (moments rep weak S P k A Λ Q hp hj)).2

theorem quenchedPackage_of_leaves (push : QuenchedMapStatement)
    (slots : QuenchedSlotsStatement) (reindex : QuenchedReindexStatement)
    (factor : QuenchedFubiniStatement) (spaces : QuenchedTupleSpaceStatement)
    (arr : QuenchedArrayTestStatement) (eval : QuenchedEvalTestStatement) :
    Contracts.QuenchedPackageStatement := by
  have rows := quenchedRows_of_reindex slots reindex factor
  have fixed := quenchedFixed_of_rows rows (quenchedOnePair_of_map push)
  have pull := quenchedPush_of_map push spaces
  have observed := quenchedObserved_of_fixed fixed pull eval
  have diagMap := quenchedDiagMap_of_map push spaces
  have diag := quenchedDiagonal_of_map push diagMap arr eval
  exact quenched_of_moments (quenchedMoments_of_observed observed diag arr)
    (quenchedWeak_of_push pull diagMap)

end Parisi
