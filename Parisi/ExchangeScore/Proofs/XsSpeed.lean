module
public import Parisi.ExchangeScore.Statements.Orders

namespace Parisi.ExchangeScore.Proofs

public theorem XsSpeed : Parisi.XsSpeedStatement := by
  intro p d L i B x s hs hc U hU2 hpos hF θ

  have hbound : ∀ σ, |(fun σ => U σ * Parisi.Spatial.score 2 x s σ) σ| ≤ 32 * U σ := by
    intro σ
    have h1 := hs 2 σ
    have h2 : (8:ℝ) * ((2:ℕ):ℝ)^2 = 32 := by norm_num
    have h3 : |Parisi.Spatial.score 2 x s σ| ≤ 32 := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (hpos σ)
    show |U σ * Parisi.Spatial.score 2 x s σ| ≤ 32 * U σ
    rw [abs_mul, abs_of_nonneg (hpos σ)]
    linarith

  have hcmp := hc (2+2) 2 (fun σ => U σ * Parisi.Spatial.score 2 x s σ) U hF hU2 32
    (by norm_num) hbound θ
  set A := Parisi.Spatial.along p i B x s (fun σ => U σ * Parisi.Spatial.score 2 x s σ) θ with hA
  set G := Parisi.Spatial.along p i B x s U θ with hG
  constructor
  · linarith [abs_nonneg A]
  · rw [abs_mul, abs_of_pos p.ht]
    calc p.t * |A| ≤ p.t * (32 * G) := mul_le_mul_of_nonneg_left hcmp p.ht.le
      _ = 32 * p.t * G := by ring

end Parisi.ExchangeScore.Proofs
