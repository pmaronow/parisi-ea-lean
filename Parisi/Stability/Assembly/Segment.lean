module
public import Parisi.Stability.Statements.Segment
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi

theorem stabilitySegment_of_parts
    (floorBound : stabilityDensityFloorStatement)
    (compare : stabilityDensityComparisonStatement)
    (cs : stabilityIntervalSquareStatement) : stabilitySegmentStatement := by
  intro v hv a b hab
  obtain ⟨c, hc, hfloor⟩ := floorBound v hv a b hab
  refine ⟨c, hc, ?_⟩
  intro H g hd hg hb
  have hft : (∫ x in Ioc a b, g x) = H b - H a := by
    rw [← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hd x) (hg.intervalIntegrable a b)
  rw [← hft]
  refine (mul_le_mul_of_nonneg_left (cs a b hab g hg) hc.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (compare v hv a b c hfloor g hg hb) (sub_nonneg.mpr hab)

theorem stabilityOrderedOscillation_of_parts
    (segment : stabilitySegmentStatement) (sq : stabilitySquareSqueezeStatement) :
    stabilityOrderedOscillationStatement := by
  intro v hv H g hd ha he a b hab
  obtain ⟨c, hc, h⟩ := segment v hv a b hab
  exact sq c (b-a) hc _ _ (fun n =>
    h (H n) (g n) (hd n) (ha n).1 (ha n).2) he

theorem stabilityOscillation_of_ordered
    (ordered : stabilityOrderedOscillationStatement) : stabilityOscillationStatement := by
  intro v hv H g hd ha he x
  rcases le_total 0 x with hx | hx
  · exact ordered v hv H g hd ha he 0 x hx
  · simpa only [neg_sub, neg_zero] using (ordered v hv H g hd ha he x 0 hx).neg

end Parisi
