module
public import Parisi.AuxPath.Statements.Project

namespace Parisi.AuxPath.Proofs

open Parisi Parisi.Spatial

private theorem sizeSq_centered_eq (d : Dim) (L : Side)
    (hD : IsProjection (centered d L)) (x : Torus d L) :
    sizeSq (centered d L x) = centered d L x x := by
  have h : ∑ z, centered d L x z * centered d L z x = centered d L x x := by
    have h0 : Parisi.Spatial.mul (centered d L) (centered d L) x x = centered d L x x :=
      congrFun (congrFun hD.2.1 x) x
    unfold Parisi.Spatial.mul at h0
    exact h0
  rw [sizeSq, ← h]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hD.1 z x, sq]

private theorem centered_diag_eq (d : Dim) (L : Side) (hS : SpectrumFacts d L)
    (x : Torus d L) :
    centered d L x x = rho d L - (Fintype.card (Torus d L) : ℝ)⁻¹ := by
  have hP : high d L x x = rho d L := (hS.2.2.2.2.2.2.1 x).1
  show high d L x x - (Fintype.card (Torus d L) : ℝ)⁻¹ = _
  rw [hP]

private theorem rho_nonneg' (d : Dim) (L : Side) : 0 ≤ rho d L := by
  unfold rho
  positivity

public theorem auxPathProjRow : Parisi.auxPathProjRowStatement := by
  unfold Parisi.auxPathProjRowStatement
  intro d L hS k x
  have hD : IsProjection (centered d L) := hS.2.2.2.2.2.1
  rw [sizeSq_centered_eq d L hD x, centered_diag_eq d L hS x]
  have hN : 0 ≤ (Fintype.card (Torus d L) : ℝ)⁻¹ := by positivity
  have hr : 0 ≤ rho d L := rho_nonneg' d L
  split_ifs
  · linarith
  · linarith

end Parisi.AuxPath.Proofs
