module

public import Parisi.Brascamp.Statements.Bounds
public import Parisi.Brascamp.Statements.Approximation
public import Parisi.Brascamp.Statements.Limit
import Mathlib.Tactic.Positivity

public section
namespace Parisi
open Local

theorem blGradient_of_direction_dual (hm : blMetricStatement)
    (hd : blDirectionStatement) (hb : blDualStatement) : blGradientStatement := by
  intro I _ _ L f hL hf hl x
  exact hb I L (fderiv ℝ f x) (hd I L f hL hf ((hm I L f hL).mp hl) x)

theorem blSmoothLip_of_gradient (hs : blSmoothStatement) (hi : blLipSquareStatement)
    (hg : blGradientStatement) (ha : blAverageStatement) : blSmoothLipStatement := by
  intro I _ _ P c hc hP L f hL hf hl
  have hf₂ := hi I P c hc hP L f hL hl
  obtain ⟨hint, havg⟩ := ha I P L f hf (hg I L f hL hf hl)
  exact ⟨hf₂, (hs I P c hc hP f hf hf₂ hint).trans havg⟩

theorem blLipschitz_of_approx_limit (hc : blLipContinuousStatement)
    (hi : blLipSquareStatement) (hs : blSmoothLipStatement)
    (ha : blApproxStatement) (hv : blVarianceLimitStatement) : blLipschitzStatement := by
  intro I _ _ P c hpos hP L f hL hf
  have hf₂ := hi I P c hpos hP L f hL hf
  have approx (n : ℕ) := ha I L f hL hf (1 / ((n : ℝ) + 1)) (by positivity)
  let g := fun n => (approx n).choose
  have hg (n : ℕ) := (approx n).choose_spec
  have hbound (n : ℕ) := hs I P c hpos hP L (g n) hL (hg n).1 (hg n).2.1
  have hlim := hv I P L f g hL (hc I L f hL hf) hf₂
    (fun n => (hg n).1.continuous) (fun n => (hbound n).1) (fun n => (hg n).2.2)
  exact ⟨hf₂, le_of_tendsto' (hlim.const_mul c) (fun n => (hbound n).2)⟩

end Parisi
