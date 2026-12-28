module
public import Parisi.ExchangeScore.Statements.Rows

public section
namespace Parisi

theorem xsCovariance_of_stars (hrow : XsRowStatement) (hstar : XsStarStatement)
    (hhit : XsHitStatement) (hsum : XsCollectStatement) : XsCovarianceStatement := by
  intro d L hK p x s hs
  exact hsum d L p x s (hrow d L hK x s hs) (hstar d L hK p x s hs) (hhit d L)

theorem xsScoreBound_of_triangle (hrow : XsRowStatement) (hpair : XsPairBoundStatement)
    (hcount : XsCountsStatement) (htri : XsTriangleStatement) : XsScoreBoundStatement := by
  intro d L hK hsum x s hs n σ
  exact htri n (Spatial.pairScore x s σ) (hpair d L hK hsum x s (hrow d L hK x s hs) σ)
    (hcount n).1

end Parisi
