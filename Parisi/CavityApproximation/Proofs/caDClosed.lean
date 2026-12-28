module
public import Parisi.CavityApproximation.Statements.LimitDerivative

namespace Parisi.CavityApproximation.Proofs

private theorem caDClosed_abs_le (D : ℕ → ℝ → ℝ) (d : ℝ → ℝ)
    (hD : TendstoUniformly D d Filter.atTop)
    (hb : ∀ n, 0 < n → ∀ h : ℝ, |D n h| ≤ 1) (h : ℝ) : |d h| ≤ 1 := by
  have hlim : Filter.Tendsto (fun n => |D n h|) Filter.atTop (nhds |d h|) :=
    (continuous_abs.tendsto (d h)).comp (hD.tendsto_at h)
  have hev : ∀ᶠ n in Filter.atTop, |D n h| ≤ 1 :=
    (Filter.eventually_gt_atTop 0).mono fun n hn => hb n hn h
  exact le_of_tendsto hlim hev

private theorem caDClosed_lip (D : ℕ → ℝ → ℝ) (d : ℝ → ℝ)
    (hD : TendstoUniformly D d Filter.atTop)
    (hL : ∀ n, 0 < n → LipschitzWith 1 (D n)) : LipschitzWith 1 d := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hlim : Filter.Tendsto (fun n => dist (D n x) (D n y)) Filter.atTop
      (nhds (dist (d x) (d y))) :=
    (hD.tendsto_at x).dist (hD.tendsto_at y)
  have hev : ∀ᶠ n in Filter.atTop, dist (D n x) (D n y) ≤ ((1 : NNReal) : ℝ) * dist x y :=
    (Filter.eventually_gt_atTop 0).mono fun n hn => (hL n hn).dist_le_mul x y
  exact le_of_tendsto hlim hev

public theorem caDClosed : Parisi.caDClosedStatement := by
  unfold Parisi.caDClosedStatement
  intro D d hD hb
  exact ⟨fun h => caDClosed_abs_le D d hD (fun n hn => (hb n hn).1) h,
    caDClosed_lip D d hD (fun n hn => (hb n hn).2)⟩

end Parisi.CavityApproximation.Proofs
