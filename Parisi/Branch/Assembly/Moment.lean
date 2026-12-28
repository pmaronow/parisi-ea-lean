module
public import Parisi.Branch.Statements.Moment
public import Parisi.Branch.Statements.Link

public section
namespace Parisi
open Branch Contracts

theorem branchPointMajor_of_squares (w : BranchWeightStatement)
    (u : BranchReciprocalStatement) (s : BranchSquaresStatement)
    (r : BranchRatioStatement) (m : BranchMajorStatement) : BranchPointMajorStatement := by
  intro n x a g
  have h := w _ (x.U a)
  have hr := r _ (x.U a) (x.Y g)
  exact m _ _ _ _ hr.1 (u _ _ (x.Y g) h) (s _ _ (x.Y g) h) hr.2

theorem branchIncident_of_variance (v : BranchVarianceStatement)
    (l : BranchLinearMomentStatement) (z : GaussianStatement) : BranchIncidentStatement := by
  intro n x τ
  obtain ⟨b, hb, hv⟩ := v n x τ
  simp only [hb, ← hv]
  exact l z _ b

theorem branchMoment_of_incident (w : BranchWeightStatement)
    (p : BranchPointMajorStatement) (i : BranchIncidentStatement)
    (s : BranchMixtureStatement) : BranchMomentStatement :=
  fun n x => ⟨p n x, fun a => s n x (i n x) a (w _ (x.U a))⟩

theorem branchDom_of_moment (m : BranchMomentStatement)
    (s : BranchSectionStatement) (o : BranchOuterStatement) : BranchDomStatement := by
  intro n x Z inst sp co f K hK hf h
  exact o n x Z f _ hf (s n x (m n x) Z f K hK hf h)

theorem branchControl_of_link (d : BranchDomStatement) (m : BranchMomentStatement)
    (l : BranchLinkStatement) (b : BranchBoundsStatement) (s : BranchSizesStatement)
    (t : BranchTermStatement) (p : BranchPrefixRuleStatement)
    (v : BranchMeasuredStatement) (c : BranchCoeffMeasStatement)
    (r : BranchNormMeasStatement) : BranchControlStatement := by
  intro n x
  obtain ⟨hy, hw, he⟩ := v n x
  have hs := s n x (b n x) (l n x) (m n x)
  have hk := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 from zero_le_two) (b n x).1)
    (Nat.cast_nonneg (α := ℝ) n)
  have hc (sel : Bool) := d n x ℂ (fun a g => x.c a g sel) _ hk (c n x hy hw he sel)
    (fun a g => (hs sel a g).2)
  have eq (sel : Bool) : x.result sel = x.iter (fun a g => x.c a g sel) := by
    unfold Site.result Local.coefficient Site.iter
    exact congrArg (fun f : x.A → x.G → ℂ => x.iter f)
      (show (fun a g => ∫ τ, x.term sel g τ ∂x.samples a g) = _ from
        funext fun a => funext fun g => (l n x a g sel).2.1)
  refine ⟨?_, (eq true).symm ▸ (hc true).2⟩
  intro sel
  have ht := fun g => (t n x sel g).1
  have hm := r n x hy hw sel ht (fun a g => p _ (x.plus a g) (n+1) _ (ht g))
  have ha := d n x ℝ (x.absMean sel) _ hk hm (fun a g => (hs sel a g).1)
  exact ⟨⟨fun a g => (l n x a g sel).1, ha.1.1, ha.1.2⟩, (hc sel).1, eq sel⟩

end Parisi
