module
public import Parisi.Branch.Statements.Site

public section
namespace Parisi
open Branch Contracts

theorem branchBounds_of_cube (cu : BranchCubeStatement) (o : BranchOverlapStatement)
    (c : BranchCenterStatement) (b : BranchBoundStatement)
    (r : ReplicasStatement) (k : SpinKernelStatement) : BranchBoundsStatement := by
  intro n x
  obtain ⟨ha, hf⟩ := cu n x.d
  obtain ⟨hs, ht⟩ := o n x hf
  exact b n x ha hs ht (c r k n x hs).2.2

theorem branchFinite_of_taylor (w : BranchWeightStatement) (b : BranchBoundsStatement)
    (t : BranchTaylorStatement) : BranchFiniteStatement := by
  intro n x a g
  have h := b n x
  exact t x.X n (x.w a g) (x.M g) (x.E g) x.d.B
    (le_trans (by exact Nat.le_succ 1) x.d.hn) (w _ (x.plus a g))
    (fun _ => (Real.exp_pos _).le) h.1 (h.2.2 g)

theorem branchPrefixRule_of_atoms (a : BranchAtomsStatement) (p : BranchPrefixStatement)
    (r : ReplicasStatement) (k : SpinKernelStatement) : BranchPrefixRuleStatement := by
  intro V inst dec H n f hf
  exact p r V H n f hf (a k V H n)

end Parisi
