module
public import Parisi.FourReplicas.Assembly.Pivot
public import Parisi.FourReplicas.Assembly.Coordinates
public import Parisi.Packages.Interface

public section
namespace Parisi
open Contracts

theorem fourReplicasPackage_of_four (h : FourReplicasStatement) :
    FourReplicasPackageStatement :=
  fun _ => h

theorem fourReplicasPackage_of_leaves
    (h₃ : FourGGThreeStatement) (h₂ : FourGGTwoStatement)
    (hm : FourMarginalStatement) (hr : FourRelabelStatement)
    (hs : FourSwapsStatement) (hp : FourSignedPowerStatement) :
    FourReplicasPackageStatement := by
  have hsng := fourSingle_of_marginal hm
  have ha := fourShared_of_two_single h₂ hsng
  have hb := fourPivot_of_three_rotate_copies_single h₃ (fourRotate_of_relabel hr)
    (fourCopies_of_relabel_swaps hr hs) hsng
  have ht := fourTests_of_shared_pivot_solve ha hb fourSolve
  have hi := fourIdentity_of_single_signed hsng (fourSigned_of_power hp)
  exact fourReplicasPackage_of_four (fourReplicas_of_tests_identity ht hi)

end Parisi
