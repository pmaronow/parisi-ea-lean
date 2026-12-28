module
public import Parisi.PinSeries.Statements.Limit

namespace Parisi.PinSeries.Proofs

open MeasureTheory Filter Topology
open Parisi Parisi.Spatial

private lemma psBoxMass_tendsto_one (hExh : PsExhaustStatement)
    (d : Dim) (w : Law (Leaves d)) :
    Tendsto (fun r => psBoxMass r w) atTop (𝓝 1) := by
  have h := hExh d w (fun _ => (1 : ℝ)) (integrable_const (1 : ℝ))
  have hint : ∫ _α, (1 : ℝ) ∂w.toMeasure = 1 := by
    simp
  rw [hint] at h
  refine h.congr fun r => ?_
  simp [psBoxMass]

private lemma psWeight_sum_eq_div {d : Dim} (r : ℕ) (w : Law (Leaves d))
    (f : Leaves d → ℝ) (hr : 0 < psBoxMass r w) :
    ∑ α : PsLeaf d r, psWeight r w α * f α.val =
      (∑ α : PsLeaf d r, w.toMeasure.real {α.val} * f α.val) / psBoxMass r w := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun α _ => ?_
  unfold psWeight
  simp only [hr, ↓reduceIte]
  ring

public theorem PsNormalize : Parisi.PsNormalizeStatement := by
  intro hExh d w f hf
  have hm : Tendsto (fun r => Parisi.psBoxMass r w) atTop (𝓝 1) :=
    psBoxMass_tendsto_one hExh d w
  have hnum := hExh d w f hf
  have hq := hnum.div hm one_ne_zero
  rw [div_one] at hq
  have hpos : ∀ᶠ r in atTop, 0 < Parisi.psBoxMass r w :=
    hm.eventually (lt_mem_nhds zero_lt_one)
  refine Tendsto.congr' ?_ hq
  filter_upwards [hpos] with r hr
  exact (psWeight_sum_eq_div r w f hr).symm

end Parisi.PinSeries.Proofs
