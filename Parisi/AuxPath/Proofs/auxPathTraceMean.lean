module
public import Parisi.AuxPath.Statements.Aggregate

namespace Parisi.AuxPath.Proofs

open Parisi Parisi.Spatial Parisi.AuxPath

public theorem auxPathTraceMean : Parisi.auxPathTraceMeanStatement := by
  unfold Parisi.auxPathTraceMeanStatement
  intro hPF hST p d L hS hlin k _hk hpair
  have hfun : (fun (z : Inputs d L → ℝ) (σ : Cube d L) =>
      sizeSq (psiLevel p k z σ) + projectedTrace σ (levelCov p z k)) =
      fun (z : Inputs d L → ℝ) (σ : Cube d L) =>
        ∑ q : Torus d L × Torus d L, centered d L q.1 q.2 * inserted p q.1 q.2 k z σ := by
    funext z σ
    rw [hST hPF p d L hS k z σ, Fintype.sum_prod_type]
  have hb : ∀ q : Torus d L × Torus d L, boundedObs (inserted p q.1 q.2 k) :=
    fun q => by
      have h := hpair q.1 q.2
      unfold pairAverage at h
      exact h.1
  rw [hfun, hlin (Torus d L × Torus d L) (fun q => centered d L q.1 q.2)
    (fun q => inserted p q.1 q.2 k) hb, Fintype.sum_prod_type]

end Parisi.AuxPath.Proofs
