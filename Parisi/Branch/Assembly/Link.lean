module
public import Parisi.Branch.Statements.Link

public section
namespace Parisi
open Branch Local

theorem branchFresh_of_snoc (s : BranchSnocStatement) (v : BranchFreshValueStatement)
    (a : BranchFreshNormStatement) : BranchFreshStatement := by
  intro X inst n w M E B b hw hM hB hE hf
  exact ⟨v X n w M E b hw (s X w n), a X n w M E B b hw hM hB hE hf (s X w n)⟩

theorem branchTerm_of_indices (l : BranchLocalityStatement) (c : BranchTermCylinderStatement)
    (i : BranchIndicesStatement) (v : BranchTermValueStatement) : BranchTermStatement := by
  intro n x b g
  have h : isBlockTest n x.outsideTest :=
    l n (Outside x.i) x.d.F (fun j => x.D.K x.i j.val)
  exact ⟨c n x h b g, funext fun u => v n x h b g u (i n x u g)⟩

theorem branchLink_of_fresh (w : BranchWeightStatement) (b : BranchBoundsStatement)
    (f : BranchFiniteStatement) (p : BranchPrefixRuleStatement)
    (t : BranchTermStatement) (e : BranchFreshStatement) : BranchLinkStatement := by
  intro n x a g sel
  obtain ⟨hc, hv⟩ := t n x sel g
  obtain ⟨hi, hm, hn⟩ := p (Outside x.i) (x.plus a g) (n+1) (x.term sel g) hc
  have h := e x.X n (x.w a g) (x.M g) (x.E g) x.d.B sel (w _ (x.plus a g))
    (fun _ => (Real.exp_pos _).le) (b n x).1 ((b n x).2.2 g) (f n x a g).1
  refine ⟨hi, hm.trans ?_, hn.trans_le ?_⟩
  · rw [hv]
    exact h.1
  · have hnorm := congrArg (fun r : (Fin (n+1) → x.X) → ℂ => fun u => ‖r u‖) hv
    change (fun u : Fin (n+1) → x.X => ‖x.term sel g (pad u)‖) =
      (fun u => ‖fresh (x.M g) (x.E g) sel u‖) at hnorm
    rw [hnorm]
    exact h.2

end Parisi
