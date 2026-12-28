module
public import Parisi.AuxLevel.Statements.Isolation

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private theorem alc_residual_diff {d : Dim} {L : Side} (p : Parameters) (j k : ℕ)
    (σ : ALSpin d L) (x : Torus d L) (z : ALInput d L) :
    alResidual p j k σ x z - alResidual p j (k + 1) σ x z =
      Real.exp (alLog p σ z) *
        (alF p j σ x z * (increment (pathPart z) k x - increment (pathPart z) (k + 1) x)
          - (alFDer p j k σ x z - alFDer p j (k + 1) σ x z)
          - alF p j σ x z * (alScore p k σ x z - alScore p (k + 1) σ x z)) := by
  unfold alResidual alMultiplier
  ring

private theorem alc_sum_split {ι : Type*} (s : Finset ι) (f g h : ι → ℝ) :
    ∑ x ∈ s, (f x - g x - h x) = ∑ x ∈ s, f x - ∑ x ∈ s, g x - ∑ x ∈ s, h x := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]

public theorem ALCollapse : Parisi.ALCollapseStatement := by
  unfold Parisi.ALCollapseStatement
  intro p d L hC hD hS
  unfold alCancel at hC
  unfold alDiv at hD
  unfold alSignedScore at hS
  unfold alCollapsed
  intro k j hv σ z
  have hkd : k ≤ depth d := by
    unfold alValid at hv
    exact (Finset.mem_Icc.mp hv.1).2

  have hN : ∑ x, alF p j σ x z * (increment (pathPart z) k x - increment (pathPart z) (k + 1) x)
      = alNoise p j k z σ :=
    hC j σ z (increment (pathPart z) k - increment (pathPart z) (k + 1))

  have hDv : ∑ x, (alFDer p j k σ x z - alFDer p j (k + 1) σ x z)
      = (if j = k then Real.sqrt (delta d) else 0) * alHess p k z σ :=
    hD k j hv σ z

  have hSc : ∑ x, alF p j σ x z * (alScore p k σ x z - alScore p (k + 1) σ x z)
      = -(Real.sqrt (delta d) / levels d) * alCross p j k z σ :=
    hS k hkd j σ z
  unfold alBalance
  rw [Finset.sum_congr rfl (fun x _ => alc_residual_diff p j k σ x z), ← Finset.mul_sum,
    alc_sum_split, hN, hDv, hSc]
  ring

end Parisi.AuxLevel.Proofs
