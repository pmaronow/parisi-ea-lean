module
public import Parisi.Branch.Statements.Density

public section
namespace Parisi
open Branch Local

theorem branchSingle_of_energy (e : BranchEnergyStatement) (u : BranchUnnormalizedStatement)
    (p : BranchPartitionStatement) (r : BranchSingleRatioStatement)
    (b : BranchExtensionStatement) (w : BranchWeightStatement) : BranchSingleStatement := by
  intro n x z
  have h := u n x (e n x) z
  exact r n x z h (p n x z (b _ x.i).1
    (w _ (x.plus (x.parts z).1 (x.parts z).2.1)) h)

theorem branchDensity_of_single (s : BranchSingleStatement) (l : BranchLiftStatement)
    (b : BranchExtensionStatement) (g : BranchGateStatement)
    (f : BranchFiberStatement) (m : BranchFiberMassStatement) : BranchDensityStatement := by
  intro n x z
  have h := b _ x.i
  have hn : 1 ≤ n := le_trans (Nat.le_succ 1) x.d.hn
  refine (f _ x.i n (x.energy z) (x.E (x.parts z).2.1) hn
    (l _ x.i n h.1) h.2 (fun v => g n v hn)).trans ?_
  change cavg (fiber (x.q z)) _ = _
  have hm := m x.X n (x.q z) (x.w (x.parts z).1 (x.parts z).2.1) (x.M (x.parts z).2.1)
    (x.s z) (x.m (x.parts z).1 (x.parts z).2.1) (s n x z)
  unfold Site.Q response cavg
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hm u, Complex.ofReal_mul, mul_assoc, mul_comm (↑(dens _ _ _ u) : ℂ)]
  rfl

end Parisi
