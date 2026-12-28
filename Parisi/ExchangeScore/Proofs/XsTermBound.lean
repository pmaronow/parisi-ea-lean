module
public import Parisi.ExchangeScore.Statements.Orders

namespace Parisi.ExchangeScore.Proofs

open Parisi Parisi.Spatial

private theorem firstAbs {d : Dim} {L : Side} {n : ℕ} {U : Test d L}
    (h : First n U) : First n (fun σ => |U σ|) := by
  intro σ τ hst
  exact congrArg abs (h σ τ hst)

private theorem termBound {d : Dim} {L : Side} (p : Parameters) (i : System)
    (B : Finset (Torus d L)) (x s : Torus d L) (hc : xsCompare p i B x s)
    (n j : ℕ) (U : Test d L) (hU : First n U) (hS : xsIterSlots n x s U)
    (hb : ∀ σ, |xsIter n j x s U σ| ≤ (8:ℝ)^j * ((n+2*j : ℕ) : ℝ)^(2*j) * |U σ|)
    (θ : ℝ) :
    |xsTerm p i B x s n U j θ| ≤
      (8*p.t)^j * ((n+2*j : ℕ) : ℝ)^(2*j) * along p i B x s (fun σ => |U σ|) θ := by
  have hcomp := hc (n+2*j) n (xsIter n j x s U) (fun σ => |U σ|) (hS j) (firstAbs hU)
    ((8:ℝ)^j * ((n+2*j : ℕ) : ℝ)^(2*j)) (by positivity) hb θ
  have hpow : (0:ℝ) ≤ p.t ^ j := pow_nonneg p.ht.le j
  unfold xsTerm
  rw [abs_mul, abs_of_nonneg hpow]
  calc p.t ^ j * |along p i B x s (xsIter n j x s U) θ|
      ≤ p.t ^ j * (((8:ℝ)^j * ((n+2*j : ℕ) : ℝ)^(2*j)) * along p i B x s (fun σ => |U σ|) θ) :=
        mul_le_mul_of_nonneg_left hcomp hpow
    _ = (8*p.t)^j * ((n+2*j : ℕ) : ℝ)^(2*j) * along p i B x s (fun σ => |U σ|) θ := by
        rw [mul_pow]
        ring

public theorem XsTermBound : Parisi.XsTermBoundStatement := by
  unfold Parisi.XsTermBoundStatement
  intro p d L i B x s hc n j U hU hS hb θ
  exact termBound p i B x s hc n j U hU hS hb θ

end Parisi.ExchangeScore.Proofs
