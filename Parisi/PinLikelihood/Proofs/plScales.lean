module
public import Parisi.PinLikelihood.Statements.Scalar

namespace Parisi.PinLikelihood.Proofs

open Parisi

theorem plScales_slope_sq (g v : ℝ) (hg : 0 < g) (hv : 0 ≤ v) :
    plSlope g v ^ 2 = g / (g + v) := by
  have hgv : (0 : ℝ) ≤ g + v := by linarith
  unfold plSlope
  rw [div_pow, Real.sq_sqrt hg.le, Real.sq_sqrt hgv]

theorem plScales_radius_sq (g v : ℝ) (hg : 0 < g) (hv : 0 ≤ v) :
    plRadius g v ^ 2 = v / (g + v) := by
  have hgv : (0 : ℝ) ≤ g + v := by linarith
  unfold plRadius
  rw [Real.sq_sqrt (div_nonneg hv hgv)]

public theorem plScales : Parisi.plScalesStatement := by
  unfold Parisi.plScalesStatement
  intro g v hg hv
  have hgv : 0 < g + v := by linarith
  have hs2 := plScales_slope_sq g v hg hv
  have hr2 := plScales_radius_sq g v hg hv
  have hr0 : 0 ≤ plRadius g v := Real.sqrt_nonneg _
  have hr2lt : plRadius g v ^ 2 < 1 := by
    rw [hr2, div_lt_one hgv]
    linarith
  have hsum : plSlope g v ^ 2 + plRadius g v ^ 2 = 1 := by
    rw [hs2, hr2, ← add_div, div_self hgv.ne']
  refine ⟨?_, hr0, ?_, hsum, hs2, hr2⟩
  · unfold plSlope
    exact div_pos (Real.sqrt_pos.mpr hg) (Real.sqrt_pos.mpr hgv)
  · nlinarith

end Parisi.PinLikelihood.Proofs
