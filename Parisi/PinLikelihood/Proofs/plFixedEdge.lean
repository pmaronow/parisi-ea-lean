module
public import Parisi.PinLikelihood.Statements.Change

namespace Parisi.PinLikelihood.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem tiltField_indep (p : Parameters) (B : Finset (Torus d L)) (y : Torus d L)
    (h g : Torus d L → ℝ) (f : Edge (Torus d L) → ℝ) :
    tiltField p B y (Sum.elim h f) = tiltField p B y (Sum.elim g f) := by
  unfold tiltField
  simp only [Sum.elim_inr]

private theorem plShift_indep (hshift : plShiftEvalStatement) (p : Parameters)
    (B : Finset (Torus d L)) (y : Torus d L) (h g : Torus d L → ℝ)
    (f : Edge (Torus d L) → ℝ) :
    plShift p B y (Sum.elim h f) = plShift p B y (Sum.elim g f) := by
  rw [hshift p d L B y, hshift p d L B y, tiltField_indep p B y h g f]

private theorem plA_fixed (hshift : plShiftEvalStatement) (p : Parameters)
    (B : Finset (Torus d L)) (h : Torus d L → ℝ) (f : Edge (Torus d L) → ℝ) :
    plA p B (Sum.elim h f) = Sum.elim (plAffineMap (fun y => plSlope p.γ (plV p B y))
      (fun y => plShift p B y (Sum.elim (fun _ => 0) f) / Real.sqrt (p.γ + plV p B y)) h) f := by
  funext c
  rcases c with y | e
  · have hs := plShift_indep hshift p B y h (fun _ => 0) f
    simp only [plA, plAffineMap, Sum.elim_inl]
    rw [hs]
  · simp only [plA, Sum.elim_inr]

public theorem plFixedEdge : Parisi.plFixedEdgeStatement := by
  unfold Parisi.plFixedEdgeStatement
  intro hprod hshift hst hnn hsc p d L B f
  have hpos : ∀ y : Torus d L, 0 < plSlope p.γ (plV p B y) := fun y =>
    (hsc p.γ (plV p B y) p.hγ (hnn p d L B y)).1
  refine ⟨fun y => plSlope p.γ (plV p B y),
    fun y => plShift p B y (Sum.elim (fun _ => 0) f) / Real.sqrt (p.γ + plV p B y),
    hpos, fun h => ⟨plA_fixed hshift p B h f, ?_⟩⟩
  rw [hprod hshift p d L B (Sum.elim h f)]
  unfold plAffineProd
  refine Finset.prod_congr rfl fun y _ => ?_
  rw [hst p.γ (plV p B y) p.hγ (hnn p d L B y), plShift_indep hshift p B y h (fun _ => 0) f]
  simp only [Sum.elim_inl]

end Parisi.PinLikelihood.Proofs
