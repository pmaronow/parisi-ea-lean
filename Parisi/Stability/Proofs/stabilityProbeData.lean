module
public import Parisi.Stability.Statements.Probe

namespace Parisi.Stability.Proofs

open Parisi

private theorem slope_sub_le (d : ℝ → ℝ) (h : stabilitySlope d) (x y : ℝ) :
    |d x - d y| ≤ |x - y| := by
  have hL : LipschitzWith 1 d := h.2.2
  have hd := hL.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hd
  exact hd

private theorem probe_lip (a b : ℝ → ℝ) (ha : stabilitySlope a) (hb : stabilitySlope b)
    (x y : ℝ) :
    |(a x - b x) - (a y - b y)| ≤ 2 * |x - y| := by
  have e : (a x - b x) - (a y - b y) = (a x - a y) - (b x - b y) := by ring
  rw [e]
  calc |(a x - a y) - (b x - b y)|
      ≤ |a x - a y| + |b x - b y| := abs_sub _ _
    _ ≤ |x - y| + |x - y| := add_le_add (slope_sub_le a ha x y) (slope_sub_le b hb x y)
    _ = 2 * |x - y| := by ring

private theorem probe_bound (a b : ℝ → ℝ) (ha : stabilitySlope a) (hb : stabilitySlope b)
    (x : ℝ) : |a x - b x| ≤ 2 := by
  have h1 : |a x| ≤ 1 := ha.2.1 x
  have h2 : |b x| ≤ 1 := hb.2.1 x
  calc |a x - b x| ≤ |a x| + |b x| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

private theorem slope_continuous (d : ℝ → ℝ) (h : stabilitySlope d) : Continuous d :=
  h.2.2.continuous

public theorem stabilityProbeData : Parisi.stabilityProbeDataStatement := by
  intro F G hF hG
  have ha : stabilitySlope (deriv G) := hG
  have hb : stabilitySlope (deriv F) := hF
  simp only [stabilityAdmissible, stabilityProbe]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have oa : deriv G (-x) = -deriv G x := ha.1 x
    have ob : deriv F (-x) = -deriv F x := hb.1 x
    rw [oa, ob]
    ring
  · intro x y
    exact probe_lip (deriv G) (deriv F) ha hb x y
  · exact (slope_continuous _ ha).sub (slope_continuous _ hb)
  · intro x
    exact probe_bound (deriv G) (deriv F) ha hb x

end Parisi.Stability.Proofs
