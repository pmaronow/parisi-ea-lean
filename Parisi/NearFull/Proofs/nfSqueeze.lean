module
public import Parisi.NearFull.Statements.Cost

namespace Parisi.NearFull.Proofs

open Filter Topology

private lemma nfScale_tendsto_zero {α : ℕ → ℝ} (h : Tendsto α atTop (𝓝 1)) :
    Tendsto (fun n => Parisi.nfScale (α n)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => Real.sqrt (α n)) atTop (𝓝 (Real.sqrt 1)) :=
    h.sqrt
  rw [Real.sqrt_one] at hs
  have hi : Tendsto (fun n => (1 : ℝ) / Real.sqrt (α n)) atTop (𝓝 ((1 : ℝ) / 1)) :=
    tendsto_const_nhds.div hs one_ne_zero
  have h2 : Tendsto (fun n => (1 : ℝ) / Real.sqrt (α n) - 1) atTop (𝓝 ((1 : ℝ) / 1 - 1)) :=
    hi.sub tendsto_const_nhds
  have h3 : Tendsto (fun n => ((1 : ℝ) / Real.sqrt (α n) - 1) ^ 2) atTop
      (𝓝 (((1 : ℝ) / 1 - 1) ^ 2)) :=
    h2.pow 2
  have h4 : (((1 : ℝ) / 1 - 1) ^ 2) = 0 := by norm_num
  rw [h4] at h3
  exact h3

public theorem nfSqueeze : Parisi.nfSqueezeStatement := by
  intro t c α f a hα hf ha0 hle
  have hS : Tendsto (fun n => Parisi.nfScale (α n)) atTop (𝓝 0) := nfScale_tendsto_zero hα
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlim : Tendsto (fun n => (t * c / 2) * Parisi.nfScale (α n) + t * c * (1 - f n))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (t * c / 2) * Parisi.nfScale (α n)) atTop
        (𝓝 ((t * c / 2) * 0)) :=
      hS.const_mul (t * c / 2)
    have h2 : Tendsto (fun n => t * c * (1 - f n)) atTop (𝓝 (t * c * (1 - 1))) :=
      (hc.sub hf).const_mul (t * c)
    have h3 := h1.add h2
    have h4 : (t * c / 2) * 0 + t * c * (1 - 1) = 0 := by ring
    rw [h4] at h3
    exact h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => ha0 n) (fun n => hle n)

end Parisi.NearFull.Proofs
