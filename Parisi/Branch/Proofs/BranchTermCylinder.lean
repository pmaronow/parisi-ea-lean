module
public import Parisi.Branch.Statements.Link

namespace Parisi.Branch.Proofs

open Parisi Parisi.Branch Parisi.Local

public theorem BranchTermCylinder : Parisi.BranchTermCylinderStatement := by
  intro n x hloc b g
  unfold isBlockTest at hloc ⊢
  intro σ τ hστ
  have hO : readOff x.d.F (weighted (fun j : Outside x.i => x.D.K x.i j.val) σ) =
      readOff x.d.F (weighted (fun j : Outside x.i => x.D.K x.i j.val) τ) :=
    hloc σ τ (fun j hj => hστ j (Nat.lt_succ_of_lt hj))
  have h0 : σ 0 = τ 0 := hστ 0 (Nat.succ_pos n)
  have hn : σ n = τ n := hστ n (Nat.lt_succ_self n)
  have hsum : (∑ j ∈ Finset.Ico 1 n, Real.exp (-2 * incident x.d.p x.D.K x.i g (σ j))) =
      ∑ j ∈ Finset.Ico 1 n, Real.exp (-2 * incident x.d.p x.D.K x.i g (τ j)) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [hστ j (Nat.lt_succ_of_lt (Finset.mem_Ico.mp hj).2)]
  unfold Site.term branchTerm
  dsimp only
  rw [hO, h0, hn, hsum]

end Parisi.Branch.Proofs
