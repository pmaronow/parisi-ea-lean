module
public import Parisi.CavityApproximation.Statements.Moments
import Mathlib.Algebra.Order.Chebyshev

namespace Parisi.CavityApproximation.Proofs

open Parisi

private theorem caAvg_sq_le_avg_sq {n : ℕ} (f : CaVec n) :
    caAvg f ^ 2 ≤ caAvg (fun i => f i ^ 2) := by
  have h := sum_div_card_sq_le_sum_sq_div_card (s := (Finset.univ : Finset (Fin n))) (f := f)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  unfold caAvg
  exact h

public theorem caJensen : Parisi.caJensenStatement := by
  unfold Parisi.caJensenStatement
  intro hrec n hn x hx
  obtain ⟨hpos, hle⟩ := hrec n hn x hx
  refine ⟨hpos, caAvg_sq_le_avg_sq x, ?_⟩
  have hB : caAvg (fun i => (x i)⁻¹) ^ 2 ≤ caAvg (fun i => ((x i)⁻¹) ^ 2) :=
    caAvg_sq_le_avg_sq (fun i => (x i)⁻¹)
  exact (pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hle 2).trans hB

end Parisi.CavityApproximation.Proofs
