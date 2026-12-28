module
public import Parisi.CavityApproximation.Statements.Moments

namespace Parisi.CavityApproximation.Proofs

open Parisi

private lemma caRecip_sum_const (n : ℕ) : (∑ _i : Fin n, (1:ℝ)) = (n:ℝ) := by
  simp

private lemma caRecip_sedrakyan {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    (∑ _i : Fin n, (1:ℝ)) ^ 2 / (∑ i, x i) ≤ ∑ i, (1:ℝ) ^ 2 / x i :=
  Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun _ : Fin n => (1:ℝ))
    (fun i _ => hx i)

private lemma caRecip_sum_inv {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, (1:ℝ) ^ 2 / x i) = ∑ i, (x i)⁻¹ := by
  simp [one_div]

public theorem caReciprocal : Parisi.caReciprocalStatement := by
  intro n hn x hx
  have hnR : (0:ℝ) < (n:ℝ) := Nat.cast_pos.mpr hn
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hS : 0 < ∑ i, x i := Finset.sum_pos (fun i _ => hx i) hne
  have hsed : (∑ _i : Fin n, (1:ℝ)) ^ 2 / (∑ i, x i) ≤ ∑ i, (x i)⁻¹ := by
    rw [← caRecip_sum_inv x]
    exact caRecip_sedrakyan x hx
  rw [caRecip_sum_const n, div_le_iff₀ hS] at hsed
  have key : (n:ℝ) / (∑ i, x i) * (n:ℝ) ≤ ∑ i, (x i)⁻¹ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hS]
    nlinarith [hsed]
  simp only [Parisi.caAvg]
  refine ⟨div_pos hS hnR, ?_⟩
  rw [inv_div, le_div_iff₀ hnR]
  exact key

end Parisi.CavityApproximation.Proofs
