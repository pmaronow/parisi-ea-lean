module
public import Parisi.GuerraFinite.Statements.Restrictions

public section
namespace Parisi

theorem gfProcessBounds_of_marginals (marginal : GFMarginalStatement)
    (moments : GFIpMomentsStatement) (lim : GFIpLimitStatement)
    (ctrl : GFLogControlStatement) : GFProcessBoundsStatement := by
  intro gauss X Ω _ _ _ _ μ _ H C d im diag
  have hm := marginal gauss X Ω μ H C d im diag
  exact ⟨ctrl X Ω μ H d hm (moments X Ω μ H d hm), lim X Ω μ H d hm⟩

end Parisi
