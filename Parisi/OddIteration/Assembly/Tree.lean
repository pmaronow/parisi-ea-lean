module
public import Parisi.OddIteration.Statements.Tree

public section
namespace Parisi
open Spatial

theorem oiSubtree_of_induction (hr : oiRankStatement) (hf : oiFoldStatement)
    (hj : oiJoinStatement) (hi : oiTreeInductionStatement) : oiSubtreeStatement :=
  hi hr hf hj

theorem oiTree_of_subtree (hr : oiRankStatement) (hs : oiSubtreeStatement) :
    oiTreeStatement := by
  intro d L m N H P Z I hm hj hH hp ht hn
  have h := hs d L m _ H P Z I hm hj hH hp ht 0 0 N (hr m _ hm hj).1 hn
  rw [show oiValue Z 0 N = Z N from funext fun i => by
        simp only [oiValue, oiDiscount, pow_zero, one_mul], Nat.sub_zero] at h
  exact h

end Parisi
