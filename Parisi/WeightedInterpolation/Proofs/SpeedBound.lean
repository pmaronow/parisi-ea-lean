module
public import Parisi.WeightedInterpolation.Statements.Arc

namespace Parisi.WeightedInterpolation.Proofs

open Topology Set Filter

private theorem scale_continuousAt_of_pos {u : ℝ} (hu : 0 < u) :
    ContinuousAt (fun a : ℝ => 1 / (2 * Real.sqrt a)) u := by
  apply ContinuousAt.div continuousAt_const
  · exact continuousAt_const.mul Real.continuous_sqrt.continuousAt
  · exact (mul_pos two_pos (Real.sqrt_pos.mpr hu)).ne'

private theorem coeff_sum_continuousAt {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ContinuousAt (fun a : ℝ => |1 / (2 * Real.sqrt a)| + |1 / (2 * Real.sqrt (1 - a))|) u := by
  have h1 : ContinuousAt (fun a : ℝ => 1 / (2 * Real.sqrt a)) u :=
    scale_continuousAt_of_pos hu0
  have hc : ContinuousAt (fun a : ℝ => 1 - a) u :=
    (continuous_const.sub continuous_id).continuousAt
  have h2 : ContinuousAt (fun a : ℝ => 1 / (2 * Real.sqrt (1 - a))) u :=
    (scale_continuousAt_of_pos (sub_pos.mpr hu1)).comp hc
  exact (continuous_abs.continuousAt.comp h1).add (continuous_abs.continuousAt.comp h2)

private theorem two_term_bound (p q X Y L : ℝ) (hX : |X| ≤ L) (hY : |Y| ≤ L) :
    |p * X - q * Y| ≤ (|p| + |q|) * L := by
  have hL : 0 ≤ L := (abs_nonneg X).trans hX
  have h1 : |p * X| ≤ |p| * L := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hX (abs_nonneg _)
  have h2 : |q * Y| ≤ |q| * L := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hY (abs_nonneg _)
  calc |p * X - q * Y| ≤ |p * X| + |q * Y| := abs_sub _ _
    _ ≤ |p| * L + |q| * L := add_le_add h1 h2
    _ = (|p| + |q|) * L := by ring

public theorem SpeedBound : Parisi.WeightedInterpolation.SpeedBoundStatement := by
  intro u hu
  obtain ⟨hu0, hu1⟩ := hu
  have hcont := coeff_sum_continuousAt hu0 hu1
  have hlt : ∀ᶠ a in 𝓝 u,
      |1 / (2 * Real.sqrt a)| + |1 / (2 * Real.sqrt (1 - a))|
        < (|1 / (2 * Real.sqrt u)| + |1 / (2 * Real.sqrt (1 - u))|) + 1 :=
    hcont.eventually_lt continuousAt_const (lt_add_one _)
  have hJ : {a : ℝ | |1 / (2 * Real.sqrt a)| + |1 / (2 * Real.sqrt (1 - a))|
      < (|1 / (2 * Real.sqrt u)| + |1 / (2 * Real.sqrt (1 - u))|) + 1} ∩ Ioo (0 : ℝ) 1
      ∈ 𝓝 u :=
    Filter.inter_mem hlt (Ioo_mem_nhds hu0 hu1)
  refine ⟨(|1 / (2 * Real.sqrt u)| + |1 / (2 * Real.sqrt (1 - u))|) + 1,
    {a : ℝ | |1 / (2 * Real.sqrt a)| + |1 / (2 * Real.sqrt (1 - a))|
      < (|1 / (2 * Real.sqrt u)| + |1 / (2 * Real.sqrt (1 - u))|) + 1} ∩ Ioo (0 : ℝ) 1,
    hJ, inter_subset_right, ?_⟩
  intro a ha X Y L hX hY
  have hfa : |1 / (2 * Real.sqrt a)| + |1 / (2 * Real.sqrt (1 - a))|
      < (|1 / (2 * Real.sqrt u)| + |1 / (2 * Real.sqrt (1 - u))|) + 1 := ha.1
  have hL : 0 ≤ L := (abs_nonneg X).trans hX
  exact (two_term_bound _ _ X Y L hX hY).trans
    (mul_le_mul_of_nonneg_right hfa.le hL)

end Parisi.WeightedInterpolation.Proofs
