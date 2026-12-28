module
public import Parisi.MomentBound.Statements.Tests

namespace Parisi.MomentBound.Proofs

open Parisi

variable {d : Dim} {L : Side}

private theorem u_eq_of_first (σ τ : Parisi.Spatial.Config d L) (h : ∀ i < 2, σ i = τ i) :
    Parisi.u σ 0 1 = Parisi.u τ 0 1 := by
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  funext x
  simp only [Parisi.u, h0, h1]

private theorem raw_eq_of_first (s : Parisi.Torus d L) (σ τ : Parisi.Spatial.Config d L)
    (h : ∀ i < 2, σ i = τ i) :
    Parisi.Spatial.raw s 0 1 σ = Parisi.Spatial.raw s 0 1 τ := by
  have hu := u_eq_of_first σ τ h
  simp only [Parisi.Spatial.raw, hu]

private theorem row_eq_of_first (s : Parisi.Torus d L) (σ τ : Parisi.Spatial.Config d L)
    (h : ∀ i < 2, σ i = τ i) :
    Parisi.Spatial.row s 0 1 σ = Parisi.Spatial.row s 0 1 τ := by
  have hu := u_eq_of_first σ τ h
  have hr := raw_eq_of_first s σ τ h
  have hphi : Parisi.Spatial.phiDiff s 0 1 σ = Parisi.Spatial.phiDiff s 0 1 τ :=
    congrArg (fun f => Parisi.Spatial.diff s f) hu
  show (fun x => Parisi.Spatial.raw s 0 1 σ x
      + Parisi.torusK d L 0 s * Parisi.Spatial.phiDiff s 0 1 σ x) =
    (fun x => Parisi.Spatial.raw s 0 1 τ x
      + Parisi.torusK d L 0 s * Parisi.Spatial.phiDiff s 0 1 τ x)
  rw [hr, hphi]

public theorem MbFirst : Parisi.MbFirstStatement := by
  intro d L
  refine ⟨?_, ?_, ?_⟩
  · intro x σ τ h
    exact congrFun (row_eq_of_first (Parisi.Spatial.unit d L) σ τ h) x
  · intro m x σ τ h
    have hx : Parisi.mbX d L σ x = Parisi.mbX d L τ x :=
      congrFun (row_eq_of_first (Parisi.Spatial.unit d L) σ τ h) x
    show Parisi.mbX d L σ x ^ (2 * m - 1) = Parisi.mbX d L τ x ^ (2 * m - 1)
    rw [hx]
  · intro x σ τ h
    exact congrFun
      (congrArg (Parisi.Spatial.act (Parisi.Spatial.high d L))
        (raw_eq_of_first (Parisi.Spatial.unit d L) σ τ h)) x

end Parisi.MomentBound.Proofs
