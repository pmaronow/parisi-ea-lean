module
public import Parisi.Regression.Statements.Bounds

public section
open MeasureTheory Filter Topology
namespace Parisi
open Local Contracts

theorem RegSiteBounds_of_substitution (tests : RegTestFactsStatement)
    (subs : RegSubstitutionStatement) (comparison : RegComparisonStatement)
    (samples : RegSampleSiteStatement) (center : RegMeanTransferStatement)
    (divide : RegDivideStatement) (recenter : RegRecenterStatement) (tri : RegTriangleStatement) :
    RegSiteBoundsStatement := by
  intro shift gauge bl gauss profile rep p C s n F ω M test hex
  have facts := tests profile rep p C s n F ω M test
  obtain ⟨h₀,hc,h₁⟩ := subs gauss rep shift gauge bl p C s n F ω M hex facts
  obtain ⟨hm,hf,_,hw,hg,hs⟩ := facts
  have h := comparison rep shift p C s
  have mu := center p C s n F ω M hm.2.2 h₀ (h _ _ hf)
  have eq := recenter p C s n F ω M ((samples rep p C s).2 (regPlain p s)).2.2.2.1 hw hg
  have small := divide _ _ _ _ _ hc h₁
  have main := tri (regShiftGG p s F ω) (regPlainGG p s F ω (regMu p s F))
    (regPlainGG p s F ω (regLambda p s F)) _ _ (2*n) _ _ _ _ _ _
    (mul_nonneg zero_le_two (Nat.cast_nonneg n)) small (h _ _ hg) eq mu
  unfold regPlainGG at main
  rw [hs, norm_neg] at main
  exact ⟨hm.1.symm ▸ mu, main⟩

theorem Regression_of_siteBounds (site : RegSiteBoundsStatement) (test : RegTestBoundStatement)
    (thinLimit : RegThinStatement) (avg : RegAverageStatement) :
    BranchStatement → ShiftedFieldsStatement → GaugeStatement → BrascampStatement →
    GaussianStatement → ProfileStatement → ReplicasStatement → RegressionStatement := by
  intro branch shift gauge bl gauss profile rep p C D hD n F ω L hn hL hF
  obtain ⟨M,hM⟩ := test C n F L hL hF
  have zero := branch p C D hD n F 0 L hn hL hF false
  have linear := branch p C D hD n F ω L hn hL hF true
  refine avg D (fun k i => ‖coefficient p (D k).K i F 0 false‖)
    (fun k i => ‖coefficient p (D k).K i F ω true‖)
    (fun k i => Real.sqrt (rowSq (D k).K i))
    (fun k i => |lawMean (fullLaw p C (D k).K i) F - lawMean (minusLaw p C (D k).K i) F|)
    (fun k i => ‖ggError p (minusLaw p C (D k).K i) F ω‖)
    (regShiftCost p M) (2*n) (Real.exp (regA p C ω)) (regGGCoeff p C n M ω)
    zero.2 linear.2 (thinLimit C D hD) (fun _ _ => abs_nonneg _) (fun _ _ => norm_nonneg _) ?_
  intro k i
  apply site shift gauge bl gauss profile rep p C ⟨D k, i, hD.1 k⟩ n F ω M hM
  intro l
  cases l
  · exact zero.1 k i
  · exact linear.1 k i

end Parisi
