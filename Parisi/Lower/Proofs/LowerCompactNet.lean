module
public import Parisi.Lower.Statements.Field

namespace Parisi.Lower.Proofs

open Filter Set Topology

private theorem limit_dist_le (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hF : ∀ n, LipschitzWith 1 (F n))
    (hlim : ∀ h, Tendsto (fun n => F n h) atTop (𝓝 (f h))) (a b : ℝ) :
    dist (f a) (f b) ≤ dist a b := by
  refine le_of_tendsto ((hlim a).dist (hlim b)) (Eventually.of_forall fun n => ?_)
  have hn := (hF n).dist_le_mul a b
  simpa using hn

private theorem fun_dist_le (F : ℝ → ℝ) (hF : LipschitzWith 1 F) (a b : ℝ) :
    dist (F a) (F b) ≤ dist a b := by
  have hn := hF.dist_le_mul a b
  simpa using hn

public theorem LowerCompactNet : Parisi.LowerCompactNetStatement := by
  intro F f hF hlim R ε hR hε
  have hε3 : (0 : ℝ) < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨t, -, htf, hcov⟩ := (isCompact_Icc (a := -R) (b := R)).finite_cover_balls hε3
  have hev : ∀ᶠ n in atTop, ∀ c ∈ t, dist (F n c) (f c) < ε / 3 :=
    (Filter.eventually_all_finite (p := fun c n => dist (F n c) (f c) < ε / 3) htf).2
      fun c _ => Metric.tendsto_nhds.mp (hlim c) (ε / 3) hε3
  filter_upwards [hev] with n hn
  intro h hh
  obtain ⟨c, hc, hhc⟩ := Set.mem_iUnion₂.mp (hcov hh)
  rw [Metric.mem_ball] at hhc
  have h1 : dist (F n h) (F n c) ≤ dist h c := fun_dist_le (F n) (hF n) h c
  have h2 : dist (f c) (f h) ≤ dist h c := by
    have := limit_dist_le F f hF hlim c h
    rwa [dist_comm c h] at this
  have h3 : dist (F n c) (f c) < ε / 3 := hn c hc
  have h4 : dist (F n h) (f h) ≤ dist (F n h) (F n c) + dist (F n c) (f h) :=
    dist_triangle _ _ _
  have h5 : dist (F n c) (f h) ≤ dist (F n c) (f c) + dist (f c) (f h) :=
    dist_triangle _ _ _
  rw [← Real.dist_eq]
  linarith

end Parisi.Lower.Proofs
