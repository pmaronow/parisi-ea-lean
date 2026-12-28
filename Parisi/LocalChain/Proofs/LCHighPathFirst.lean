module
public import Parisi.LocalChain.Statements.High

namespace Parisi.LocalChain.Proofs

private theorem u_slots_eq {V : Type} (σ τ : ℕ → Parisi.Spin V)
    (h : ∀ i < 2, σ i = τ i) : Parisi.u σ 0 1 = Parisi.u τ 0 1 := by
  have h0 : σ 0 = τ 0 := h 0 (by norm_num)
  have h1 : σ 1 = τ 1 := h 1 (by norm_num)
  funext x
  simp only [Parisi.u, h0, h1]

private theorem row_repr {d : Parisi.Dim} {L : Parisi.Side} (s : Parisi.Torus d L)
    (σ : Parisi.Spatial.Config d L) (x : Parisi.Torus d L) :
    Parisi.Spatial.row s 0 1 σ x =
      (Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ 0 1) x
        - Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ 0 1) (x + s))
      + Parisi.torusK d L 0 s * (Parisi.u σ 0 1 x - Parisi.u σ 0 1 (x + s)) := rfl

private theorem edge_first {d : Parisi.Dim} {L : Parisi.Side} (x y : Parisi.Torus d L) :
    Parisi.Spatial.First 2 (Parisi.lcHighEdge x y) := by
  intro σ τ h
  show Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ 0 1) x
      - Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ 0 1) y
    = Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u τ 0 1) x
      - Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u τ 0 1) y
  rw [u_slots_eq σ τ h]

private theorem row_first {d : Parisi.Dim} {L : Parisi.Side} (s : Parisi.Torus d L) :
    Parisi.Spatial.First 2 (Parisi.lcHighRow s) := by
  intro σ τ h
  show Parisi.Spatial.row s 0 1 σ 0 = Parisi.Spatial.row s 0 1 τ 0
  rw [row_repr, row_repr, u_slots_eq σ τ h]

public theorem LCHighPathFirst : Parisi.LCHighPathFirstStatement := by
  unfold Parisi.LCHighPathFirstStatement
  intro d L x y
  exact ⟨edge_first x y, row_first x⟩

public theorem _root_.Parisi.LCHighPathFirst : Parisi.LCHighPathFirstStatement :=
  Parisi.LocalChain.Proofs.LCHighPathFirst

end Parisi.LocalChain.Proofs
