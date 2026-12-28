module
public import Parisi.ProfileLimit.Statements.Concentration

namespace Parisi.ProfileLimit.Proofs

open Filter Topology

private theorem corr_tendsto_zero {δ b : ℕ → ℝ} (C : ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun k => C * Real.sqrt (δ k) + b k) atTop (𝓝 0) := by
  have hs : Tendsto (fun k => Real.sqrt (δ k)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hδ
  rw [Real.sqrt_zero] at hs
  have hcs : Tendsto (fun k => C * Real.sqrt (δ k)) atTop (𝓝 (C * 0)) :=
    hs.const_mul C
  have := hcs.add hb
  simpa using this

private theorem upper_tendsto {a δ b : ℕ → ℝ} {c C P : ℝ}
    (ha : Tendsto a atTop (𝓝 P)) (hδ : Tendsto δ atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun k => a k + c * (C * Real.sqrt (δ k) + b k)) atTop (𝓝 P) := by
  have hc0 := (corr_tendsto_zero C hδ hb).const_mul c
  have := ha.add hc0
  simpa using this

public theorem plimTraceLimit : Parisi.plimTraceLimitStatement := by
  intro a m₁ m₂ δ b c C P I hc ha hδ hb hle hI
  have hup := upper_tendsto ha hδ hb (c := c) (C := C)
  have hineq : ∀ᶠ k in atTop,
      a k - c * (m₁ k - m₂ k) ≤ a k + c * (C * Real.sqrt (δ k) + b k) := by
    filter_upwards [hle] with k hk
    have h1 : m₂ k - m₁ k ≤ C * Real.sqrt (δ k) + b k := by linarith
    have h2 : c * (m₂ k - m₁ k) ≤ c * (C * Real.sqrt (δ k) + b k) :=
      mul_le_mul_of_nonneg_left h1 hc
    have e : a k - c * (m₁ k - m₂ k) = a k + c * (m₂ k - m₁ k) := by ring
    rw [e]
    linarith
  exact le_of_tendsto_of_tendsto hI hup hineq

end Parisi.ProfileLimit.Proofs
