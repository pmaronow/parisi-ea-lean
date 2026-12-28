module
public import Parisi.SiteSwap.Statements.Sampling

namespace Parisi.SiteSwap.Proofs

open Parisi

private theorem u_eq_of_slots {d : Dim} {L : Side} (σ τ : Parisi.Spatial.Config d L)
    (a b : ℕ) (ha : σ a = τ a) (hb : σ b = τ b) : Parisi.u σ a b = Parisi.u τ a b := by
  funext y
  simp only [Parisi.u, congrFun ha y, congrFun hb y]

private theorem phiDiff_eq_of_u {d : Dim} {L : Side} (s : Parisi.Torus d L) (a b : ℕ)
    (σ τ : Parisi.Spatial.Config d L) (h : Parisi.u σ a b = Parisi.u τ a b)
    (x : Parisi.Torus d L) :
    Parisi.Spatial.phiDiff s a b σ x = Parisi.Spatial.phiDiff s a b τ x := by
  simp only [Parisi.Spatial.phiDiff, h]

private theorem row_eq_of_u {d : Dim} {L : Side} (s : Parisi.Torus d L) (a b : ℕ)
    (σ τ : Parisi.Spatial.Config d L) (h : Parisi.u σ a b = Parisi.u τ a b)
    (x : Parisi.Torus d L) :
    Parisi.Spatial.row s a b σ x = Parisi.Spatial.row s a b τ x := by
  simp only [Parisi.Spatial.row, Parisi.Spatial.raw, Parisi.Spatial.phiDiff, h]

public theorem siteSwapPairSlots : Parisi.siteSwapPairSlotsStatement := by
  unfold Parisi.siteSwapPairSlotsStatement
  intro d L x s n a b ha hb
  constructor
  · intro σ τ h
    have hu := u_eq_of_slots σ τ a b (h a ha) (h b hb)
    simp only [Parisi.siteSwapAbsRow, row_eq_of_u s a b σ τ hu x]
  · intro σ τ h
    have hu := u_eq_of_slots σ τ a b (h a ha) (h b hb)
    simp only [Parisi.Spatial.pairScore, phiDiff_eq_of_u s a b σ τ hu x,
      row_eq_of_u s a b σ τ hu x]

end Parisi.SiteSwap.Proofs
