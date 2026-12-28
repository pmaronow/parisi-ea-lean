module
public import Parisi.Branch.Statements.Product

namespace Parisi.Branch.Proofs

open Parisi Parisi.Branch

private theorem avg_add_const_mul {α : Type} [Fintype α] (w f g : α → ℝ) (c : ℝ) :
    avg w (fun u => f u + c * g u) = avg w f + c * avg w g := by
  unfold avg
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

public theorem BranchAbsolute : Parisi.BranchAbsoluteStatement := by
  intro X _ n w M hf s hs
  dsimp only
  intro hpt hsig
  unfold facts at hf
  obtain ⟨hprob, hm0, htail, _⟩ := hf
  have hmu : ∀ u : Fin n → X, 0 ≤ mass (n := n) w u := by
    unfold prob at hprob
    exact hprob.1
  have ht : 0 ≤ s * avg w M := mul_nonneg hs hm0

  have step1 : avg (mass (n := n) w) (fun u => |rem M (avg w M) s u|) ≤
      avg (mass (n := n) w)
        (fun u => rem M (avg w M) s u + 2 * n * (s * avg w M) * s * tail M u) := by
    unfold avg
    exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hpt u) (hmu u)

  have step2 : avg (mass (n := n) w)
        (fun u => rem M (avg w M) s u + 2 * n * (s * avg w M) * s * tail M u) =
      avg (mass (n := n) w) (rem M (avg w M) s) +
        2 * n * (s * avg w M) * s * avg (mass (n := n) w) (tail M) := by
    exact avg_add_const_mul (mass (n := n) w) (rem M (avg w M) s) (tail M)
      (2 * n * (s * avg w M) * s)

  rw [htail, hsig] at step2

  have h4 : (s * avg w M) ^ 2 / (1 + s * avg w M) ≤ (s * avg w M) ^ 2 :=
    div_le_self (sq_nonneg _) (by linarith)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h5 : 2 * (n : ℝ) * (s * avg w M) * s * (((n : ℝ) - 1) * avg w M) =
      2 * (n : ℝ) * ((n : ℝ) - 1) * (s * avg w M) ^ 2 := by
    ring
  have h6 : 0 ≤ 2 * (n : ℝ) * (s * avg w M) ^ 2 := by positivity
  unfold errorFactor
  nlinarith [step1, step2, h4, h5, h6]

end Parisi.Branch.Proofs
