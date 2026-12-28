module
public import Parisi.OddExpansion.Statements.Blend

namespace Parisi.OddExpansion.Proofs

open Parisi.Spatial

private theorem oe_first_lin {d : Dim} {L : Side} {n : ℕ} {F G : Test d L}
    (hF : First n F) (hG : First n G) (a b : ℝ) :
    First n (fun σ => a * F σ + b * G σ) := by
  intro σ τ h
  simp only [hF σ τ h, hG σ τ h]

public theorem oeCorrectionLinear : Parisi.oeCorrectionLinearStatement := by
  intro p d L hL i B k U V a b hU hV hR
  obtain ⟨q, -, hq⟩ := hL i B k
  have hpt : ∀ σ, (Parisi.oeMixForm a b U V).value σ 0
      = a * U.value σ 0 + b * V.value σ 0 :=
    fun σ => hR.2.1 σ 0
  have hH : First k (fun σ => (Parisi.oeMixForm a b U V).value σ 0) := by
    have hfun : (fun σ => (Parisi.oeMixForm a b U V).value σ 0)
        = fun σ => a * U.value σ 0 + b * V.value σ 0 := funext hpt
    rw [hfun]
    exact oe_first_lin (hU 0) (hV 0) a b
  rw [hq _ hH, hq _ (hU 0), hq _ (hV 0), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [hpt]
  ring

end Parisi.OddExpansion.Proofs
