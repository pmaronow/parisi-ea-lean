module

public import Parisi.Brascamp.Statements.Moments
import Mathlib.Tactic.Linarith

public section
namespace Parisi
open Local

theorem blQuadratic_of_tangent_linear (ht : blTangentStatement) (hb : blLinearStatement) :
    blQuadraticStatement := by
  intro I _ _ U c hc hU hcurv
  obtain ⟨C, hC⟩ := hb I (fderiv ℝ U 0) c hc
  refine ⟨C - U 0, fun x => ?_⟩
  linarith only [ht I U c hU hcurv x, hC x]

theorem blMoment_of_quadratic_gaussian (hq : blQuadraticStatement)
    (hg : blGaussianStatement) (hw : blWeightStatement) : blMomentStatement := by
  intro I _ _ P c hc hP
  obtain ⟨U, hU, hcurv, hd⟩ := hP
  obtain ⟨C, hC⟩ := hq I U c hc hU hcurv
  exact hw I P U (c / 4) C hU.continuous hd hC (hg I _ (div_pos hc (by norm_num)))

theorem blLipContinuous_of_metric (hm : blMetricStatement) : blLipContinuousStatement := by
  intro I _ L f hL hf
  have h := ((hm I L f hL).mp hf).continuous.comp (blRaw I).symm.continuous
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using h

theorem blLipSquare_of_moment_growth (hm : blMomentStatement)
    (hcont : blLipContinuousStatement) (hg : blGrowthStatement) : blLipSquareStatement := by
  intro I _ _ P c hc hP L f hL hf
  exact hg I P L f (hm I P c hc hP) (hcont I L f hL hf) hf

end Parisi
