module
public import Parisi.SwapRemainder.Statements.OddTail

namespace Parisi.SwapRemainder.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem sizeSq_gate_le {g v : Spatial.Vec d L} (h : ∀ y, |g y| ≤ 1) :
    sizeSq (fun y => g y * v y) ≤ sizeSq v := by
  unfold sizeSq
  refine Finset.sum_le_sum fun y _ => ?_
  show (g y * v y) ^ 2 ≤ v y ^ 2
  have h2 : g y ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [h y, abs_nonneg (g y)]
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg (v y)) h2

private theorem sROddU_apply (N : Spatial.Node d L) (F : Spatial.Field d L)
    (σ : Spatial.Config d L) :
    sROddU N F σ = fun y =>
      N.input.value σ y * act (sRTranspose (matrix N.chain σ)) (F σ) y := by
  funext y
  show ∑ x, F σ x * matrix N.chain σ false x y * N.input.value σ y =
    N.input.value σ y * ∑ x, matrix N.chain σ false x y * F σ x
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

private theorem sROddW_apply (N : Spatial.Node d L) (b s : Torus d L)
    (F : Spatial.Field d L) (σ : Spatial.Config d L) :
    sROddW N F b s σ = fun y =>
      (-N.input.value σ y) * act (sRTranspose (column N.chain b s σ)) (F σ) y :=
  rfl

public theorem SROddNorm : Parisi.SROddNormStatement := by
  intro _ _ N F b s σ a c hin hA hC
  obtain ⟨_, hA2⟩ := hA
  obtain ⟨_, hC2⟩ := hC
  constructor
  · rw [sROddU_apply N F σ]
    exact (sizeSq_gate_le hin).trans (hA2 (F σ))
  · rw [sROddW_apply N b s F σ]
    exact (sizeSq_gate_le fun y => by rw [abs_neg]; exact hin y).trans (hC2 (F σ))

end Parisi.SwapRemainder.Proofs
