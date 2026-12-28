module
public import Parisi.Factor.Statements.Comparison

@[expose] public section
namespace Parisi
open Local

theorem faScoreLip_of_dot (dot : faDotStatement) : faScoreLipStatement := by
  intro V _ _ s W hW a
  refine ⟨Real.sqrt (s^2 * sqNorm a), Real.sqrt_nonneg _, ?_⟩
  have h : 0 ≤ sqNorm a := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  intro x y
  rw [Real.sq_sqrt (mul_nonneg (sq_nonneg _) h)]
  exact dot V s W hW a x y

theorem faScaledMetric_of_height (coeff : faMetricStatement) (height : faHeightSqStatement) :
    faScaledMetricStatement := by
  intro V _ n K F s L θ v w hF
  rw [height V n K (s*L) v w, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (coeff V n K F L θ v w hF) (sq_nonneg _)

theorem faIncrement_of_metric (metric : faScaledMetricStatement) (dot : faDotStatement) :
    faIncrementStatement := by
  intro V _ _ n K F s L θ W hF hW v w x y
  have sub (a b c : V → ℝ) : lin a c - lin b c = lin (a-b) c := by
    simp only [lin, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [sub _ _ (W x), sub _ _ (W y)]
  have hz : 0 ≤ sqNorm (x-y) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  exact (dot V s W hW _ x y).trans
    (mul_le_mul_of_nonneg_right (metric V n K F s L θ v w hF) hz)

theorem faCompare_of_increments (single : faScoreLipStatement) (inc : faIncrementStatement) :
    faCompareStatement := by
  rintro ⟨D, hD, hmax⟩
  refine ⟨D, hD, ?_⟩
  intro V _ _ n K F s L θ W P hP hF hW
  exact hmax (Features V) (Pairs n × V) (FaSigns n V) P
    (fun v x => lin (faCoeff K F θ v) (W x)) (faHeight K (s*L)) hP
    (fun v => single V s W hW (faCoeff K F θ v)) (inc V n K F s L θ W hF hW)

end Parisi
