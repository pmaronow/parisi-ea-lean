module
public import Parisi.Branch.Statements.Field

public section
namespace Parisi
open Branch

theorem branchRegular_of_measured (m : BranchMeasuredStatement)
    (q : BranchQMeasStatement) (f : BranchFiniteStatement) : BranchRegularStatement := by
  intro n x
  obtain ⟨hy, hw, he⟩ := m n x
  have h := q n x hy hw he
  exact ⟨h.1, h.2.1, fun a g s hs => ((f n x a g).2 s hs).1⟩

theorem branchTiltSections_of_regular (q : BranchRegularStatement)
    (s : BranchFieldSectionsStatement) (m : BranchMeasuredStatement)
    (t : BranchQMeasStatement) : BranchTiltSectionsStatement := by
  intro n x ε hε
  obtain ⟨hy, hw, he⟩ := m n x
  exact s n x (fun a g h => x.Q a g (arg ε h)) x.d.B ((t n x hy hw he).2.2 ε)
    (fun a g h => (q n x).2.2 a g (arg ε h) (mul_pos hε (Real.exp_pos _)).le)

theorem branchLocalError_of_scalar (m : BranchFieldMomentsStatement)
    (s : BranchTiltSectionsStatement) (r : BranchScalarErrorStatement)
    (e : BranchScaleErrorStatement) (b : BranchBoundsStatement)
    (u : BranchMomentStatement) (f : BranchFiniteStatement) : BranchLocalErrorStatement := by
  intro n x ε hε a g
  have h := r x.d.p ε _ _ _ _ (m x.d.p ε) ((s n x ε hε).1 a g)
    (e n x (b n x) (u n x) (f n x) ε hε a g)
  exact h.trans_eq (mul_right_comm _ _ _)

theorem branchExpansion_of_local (e : BranchLocalErrorStatement)
    (s : BranchTiltSectionsStatement) (l : BranchIterLinearStatement)
    (r : BranchIterBoundStatement) (k : BranchConstantsStatement)
    (c : BranchControlStatement) (m : BranchMomentStatement)
    (b : BranchBoundsStatement) : BranchExpansionStatement := by
  intro n x
  obtain ⟨hj, hk, ht⟩ := k n x (b n x)
  obtain ⟨hc, hd⟩ := c n x
  refine ⟨hj, hk, hd, ?_⟩
  intro ε hε
  have h := l n x (x.atTilt ε) (fun a g => x.c a g false) (fun a g => x.c a g true)
    (linFactor x.d.p ε) (s n x ε hε).2 (hc false).2.1 (hc true).2.1
  have hv := r n x _ _ (m n x) h.1 (ht ε).1 (e n x ε hε)
  unfold Site.expanded Site.shifted
  rw [(hc false).2.2, (hc true).2.2, ← h.2]
  exact hv.trans_eq (ht ε).2

end Parisi
