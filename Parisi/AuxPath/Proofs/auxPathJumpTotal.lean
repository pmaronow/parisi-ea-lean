module
public import Parisi.AuxPath.Statements.Aggregate

namespace Parisi.AuxPath.Proofs

open Parisi Parisi.AuxPath Parisi.Spatial

private theorem sizeSq_split (p : Parameters) (d : Dim) (L : Side) (hlin : linearMean p d L)
    (k : ℕ) (hb : ∀ x : Torus d L, boundedObs (changeSq p x k)) :
    pathMean p 1 (fun (z : Inputs d L → ℝ) _ =>
        sizeSq (levelGradient p z (k+1) - levelGradient p z k)) =
      ∑ x : Torus d L, pathMean p 1 (changeSq p x k) := by
  have h := hlin (Torus d L) (fun _ => (1 : ℝ)) (fun x => changeSq p x k) hb
  simp only [one_mul] at h
  have hF : pathMean p 1 (fun (z : Inputs d L → ℝ) _ =>
        sizeSq (levelGradient p z (k+1) - levelGradient p z k)) =
      pathMean p 1 (fun (z : Inputs d L → ℝ) (σ : Spin (Torus d L)) =>
        ∑ x : Torus d L, changeSq p x k z σ) := by
    congr 1
  rw [hF]
  exact h

public theorem auxPathJumpTotal : Parisi.auxPathJumpTotalStatement := by
  intro p d L hlin hjump hsum
  unfold avgJumpBound
  have hbd : ∀ k : ℕ, k ∈ Finset.range (Parisi.Spatial.depth d) →
      ∀ x : Torus d L, boundedObs (changeSq p x k) := by
    intro k hk x
    obtain ⟨h1, _, _⟩ := hjump x k (Finset.mem_range.mp hk)
    exact h1
  rw [Finset.sum_congr rfl (fun k hk => sizeSq_split p d L hlin k (hbd k hk)), Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun x _ => hsum x) ?_
  simp

end Parisi.AuxPath.Proofs
