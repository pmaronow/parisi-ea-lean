module
public import Parisi.OddExpansion.Statements.Finite

namespace Parisi.OddExpansion.Proofs

open Parisi.Spatial

private theorem u_congr_of_slots {d : Dim} {L : Side} (σ τ : Config d L) (a b : ℕ)
    (ha : σ a = τ a) (hb : σ b = τ b) : Parisi.u σ a b = Parisi.u τ a b := by
  funext x
  simp only [Parisi.u, congrFun ha x, congrFun hb x]

private theorem shift_field_congr {d : Dim} {L : Side} (S : Shift d L) (σ τ : Config d L)
    (x : Torus d L) (h : Parisi.u σ S.a S.a' = Parisi.u τ S.a S.a') :
    S.field σ x = S.field τ x := by
  have hr : raw S.s S.a S.a' σ = raw S.s S.a S.a' τ := by
    show diff S.s (act (torusK d L) (Parisi.u σ S.a S.a')) =
      diff S.s (act (torusK d L) (Parisi.u τ S.a S.a'))
    rw [h]
  show act (high d L) (raw S.s S.a S.a' σ) (x + S.b) =
    act (high d L) (raw S.s S.a S.a' τ) (x + S.b)
  rw [hr]

public theorem oeShiftFirst : Parisi.oeShiftFirstStatement := by
  intro d L S r n R hOK x σ τ hστ
  obtain ⟨_, _, _, _, ha, ha', _⟩ := hOK
  exact shift_field_congr S σ τ x (u_congr_of_slots σ τ S.a S.a' (hστ _ ha) (hστ _ ha'))

end Parisi.OddExpansion.Proofs
