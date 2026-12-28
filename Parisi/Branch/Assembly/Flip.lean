module
public import Parisi.Branch.Statements.Flip
public import Parisi.Branch.Statements.Link

public section
namespace Parisi
open Branch Contracts

theorem branchPosLaw_of_density (d : BranchDensityStatement) (a : BranchAgreeStatement)
    (p : BranchPositiveStatement) : BranchPosLawStatement := by
  intro n x k z
  change _ = (k (x.H z) : ℂ) * x.Q (x.parts z).1 (x.parts z).2.1 (x.s z)
  rw [← d n x z]
  unfold Site.positive spinSum cavg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by
    rw [p n x (a n x) k z u, mul_left_comm]

theorem branchCovLaw_of_flip (l : BranchFlipLawStatement) (s : BranchFlipSignsStatement)
    (f : BranchFlipTestStatement) (a : BranchAgreeStatement) (p : BranchPosLawStatement)
    (r : BranchRelabelStatement) (t : BranchTestCylinderStatement)
    (c : BranchLocalityStatement) (v : BranchPrefixRuleStatement)
    (g : GaugeStatement) : BranchCovLawStatement := by
  intro n x
  have h := l g n x
  have hf := f n x (a n x) (s n x).1 (s n x).2
  refine ⟨h, ?_⟩
  intro k z
  have hc := t n x (c n _ x.d.F (x.D.K x.i)) k z
  exact (v _ (x.energy z) n _ hc).2.1.trans (r n x h hf (p n x) k z)

theorem branchReduction_of_split (q : BranchRegularStatement) (s : BranchSplitStatement)
    (i : BranchSplitIntegralStatement) (p : BranchPieceStatement)
    (c : BranchCovLawStatement) (d : BranchDoubleStatement) : BranchReductionStatement := by
  intro n x k R hk
  obtain ⟨hm, hb⟩ := p n x (q n x) k R hk
  obtain ⟨hi, hf, h⟩ := i n x (s n x) (x.splitTest k) _ hm hb
  exact ⟨hf.2, (d n x (c n x).1 (c n x).2 k hm (s n x) hi).trans
    (congrArg (fun v : ℂ => 2 * v) h)⟩

end Parisi
