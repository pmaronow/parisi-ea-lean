module
public import Parisi.MomentBound.Statements.Self

namespace Parisi.MomentBound.Proofs

private theorem u_move_eq {d : Parisi.Dim} {L : Parisi.Side}
    (σ : Parisi.Spatial.Config d L) (x y : Parisi.Torus d L) (i j : ℕ) :
    Parisi.u (Parisi.Spatial.move σ x) i j y = Parisi.u σ i j (x + y) :=
  rfl

private theorem u_flip_eq {d : Parisi.Dim} {L : Parisi.Side}
    (σ : Parisi.Spatial.Config d L) (a y : Parisi.Torus d L) (i j : ℕ) :
    Parisi.u (Parisi.Spatial.flipped σ a) i j y = Parisi.u σ i j (a - y) :=
  rfl

private theorem mbInput_value_eq {d : Parisi.Dim} {L : Parisi.Side}
    (σ : Parisi.Spatial.Config d L) (x : Parisi.Torus d L) :
    (Parisi.mbInput d L).value σ x
      = 1 / 2 * Parisi.u σ 0 1 x + -(1 / 2) * Parisi.u σ 0 1 (x + Parisi.Spatial.unit d L) := by
  simp only [Parisi.Spatial.Form.value, Parisi.mbInput, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, u_move_eq]

private theorem phiDiff_eq {d : Parisi.Dim} {L : Parisi.Side}
    (σ : Parisi.Spatial.Config d L) (x : Parisi.Torus d L) :
    Parisi.Spatial.phiDiff (Parisi.Spatial.unit d L) 0 1 σ x
      = Parisi.u σ 0 1 x - Parisi.u σ 0 1 (x + Parisi.Spatial.unit d L) :=
  rfl

public theorem MbPhi : Parisi.MbPhiStatement := by
  intro d L
  refine ⟨fun σ x => ?_, ?_⟩
  · rw [mbInput_value_eq, phiDiff_eq]
    ring
  · unfold Parisi.Spatial.IsOdd
    intro σ x
    have h1 : x + x + Parisi.Spatial.unit d L - x = x + Parisi.Spatial.unit d L := by abel
    have h2 : x + x + Parisi.Spatial.unit d L - (x + Parisi.Spatial.unit d L) = x := by abel
    rw [mbInput_value_eq, mbInput_value_eq]
    simp only [u_flip_eq, h1, h2]
    ring

end Parisi.MomentBound.Proofs
