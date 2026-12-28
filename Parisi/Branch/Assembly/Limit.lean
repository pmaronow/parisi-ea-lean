module
public import Parisi.Branch.Statements.Limit

public section
namespace Parisi
open Branch Contracts

theorem branchLimit_of_compare (l : BranchLipschitzStatement) (f : BranchFactorLimitStatement)
    (m : BranchMeanCapStatement) (s : BranchSizeStatement) (r : BranchRemoveStatement)
    (c : BranchCompareStatement) (h : FactorStatement) : BranchLimitStatement := by
  intro n d D hr ε hε
  let k := fun R => cap d.p (shift ε) R
  let u := fun R => size D (fun j i => (d.site D hr j i).cov (k R))
  refine r (d.S D hr ε) u (cost d.p (shift ε) d.B)
    (s D (fun j i => (d.site D hr j i).shifted ε)) ?_ ?_
  · exact fun R hR => f h n d D hr (k R) (l d.p (shift ε) R d.ω hR)
  · intro R hR j
    exact m (D j).V (fun i => (d.site D hr j i).shifted ε)
      (fun i => (d.site D hr j i).cov (k R)) _ (fun i => c n (d.site D hr j i) ε R hε hR)

theorem branchExtract_of_expansion (e : BranchExpansionStatement) (s : BranchSizeStatement)
    (l : BranchLimitStatement) (t : BranchTriangleStatement) (m : BranchAverageStatement)
    (a : BranchConstantStatement) (b : BranchLinearStatement) : BranchExtractStatement := by
  intro n d D hr
  let c := Real.exp (2*d.p.γ)
  have hc : 0 < c := Real.exp_pos _
  have h := e n (d.site D hr 0 (Classical.choice (D 0).inhabited))
  have v (ε : ℝ) (he : 0 < ε) (k : ℕ) :
      averages ε c d.J d.K (d.T D hr false k) (d.T D hr true k) (d.S D hr ε k) := by
    let x := fun i => d.site D hr k i
    refine m (D k).V ε c d.J d.K (fun i => (x i).result false)
      (fun i => (x i).result true) (fun i => (x i).shifted ε) ?_
    intro i
    have y := e n (x i)
    exact t ε c d.J d.K _ _ _ he hc y.2.2.1 (y.2.2.2 ε he)
  have ha := a (d.T D hr false) (d.S D hr) c d.J d.K hc h.1 h.2.1
    (s D (fun k i => (d.site D hr k i).result false)) (l n d D hr)
    (fun ε he k => (v ε he k).1)
  have hb := b (d.T D hr false) (d.T D hr true) (d.S D hr) c d.K hc h.2.1
    (s D (fun k i => (d.site D hr k i).result true)) ha (l n d D hr)
    (fun ε he k => (v ε he k).2)
  exact fun sel => by cases sel <;> assumption

theorem branch_of_extract (c : BranchControlStatement)
    (e : BranchExtractStatement) : BranchStatement := by
  intro p C D hr n F ω L hn hL hF sel
  let d : Setup n := ⟨p, C, F, ω, L, hn, hL, hF⟩
  exact ⟨fun k i => ((c n (d.site D hr k i)).1 sel).1, e n d D hr sel⟩

end Parisi
