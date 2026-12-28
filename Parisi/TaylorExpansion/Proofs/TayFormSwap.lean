module
public import Parisi.TaylorExpansion.Statements.Forms

namespace Parisi.TaylorExpansion.Proofs

private theorem swap_shift {d : Parisi.Dim} {L : Parisi.Side}
    (x h k z : Parisi.Torus d L) :
    Equiv.swap (x + h) (x + k) (x + z) = x + Equiv.swap h k z := by
  have e1 : (x + z = x + h) ↔ (z = h) := ⟨add_left_cancel, fun e => by rw [e]⟩
  have e2 : (x + z = x + k) ↔ (z = k) := ⟨add_left_cancel, fun e => by rw [e]⟩
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  simp only [e1, e2]
  split_ifs <;> rfl

private theorem move_swap {d : Parisi.Dim} {L : Parisi.Side}
    (σ : Parisi.Spatial.Config d L) (x h k : Parisi.Torus d L) :
    Parisi.Spatial.move (fun i => σ i ∘ Equiv.swap (x + h) (x + k)) x =
      fun i => Parisi.Spatial.move σ x i ∘ Equiv.swap h k := by
  funext i z
  simp only [Parisi.Spatial.move, Function.comp_apply]
  rw [swap_shift]

private def swapAtom {d : Parisi.Dim} {L : Parisi.Side} (h k : Parisi.Torus d L)
    (a : Parisi.Spatial.Atom d L) : Parisi.Spatial.Atom d L :=
  ⟨a.scalar, a.offsets.image (Equiv.swap h k), Parisi.Spatial.swapTest h k a.test⟩

private def swapForm {d : Parisi.Dim} {L : Parisi.Side} (h k : Parisi.Torus d L)
    (F : Parisi.Spatial.Form d L) : Parisi.Spatial.Form d L :=
  ⟨F.width, F.atoms.map (swapAtom h k)⟩

private theorem swapForm_mass {d : Parisi.Dim} {L : Parisi.Side}
    (h k : Parisi.Torus d L) (F : Parisi.Spatial.Form d L) :
    (swapForm h k F).mass = F.mass := by
  simp only [Parisi.Spatial.Form.mass, swapForm, List.map_map]
  rfl

private theorem swapForm_value {d : Parisi.Dim} {L : Parisi.Side}
    (h k : Parisi.Torus d L) (F : Parisi.Spatial.Form d L) :
    (swapForm h k F).value =
      fun σ x => Parisi.Spatial.swapTest (x + h) (x + k) (fun τ => F.value τ x) σ := by
  funext σ x
  show ((F.atoms.map (swapAtom h k)).map
      (fun a => a.scalar * a.test (Parisi.Spatial.move σ x))).sum =
    ((F.atoms.map (fun a => a.scalar *
      a.test (Parisi.Spatial.move (fun i => σ i ∘ Equiv.swap (x + h) (x + k)) x))).sum)
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [move_swap]
  rfl

private theorem swapForm_valid {d : Parisi.Dim} {L : Parisi.Side}
    (h k : Parisi.Torus d L) (F : Parisi.Spatial.Form d L) (n R : ℕ)
    (hV : F.Valid n R) (hh : Parisi.Spatial.radius h ≤ R)
    (hk : Parisi.Spatial.radius k ≤ R) : (swapForm h k F).Valid n R := by
  intro a ha
  have ha' : a ∈ F.atoms.map (swapAtom h k) := ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha'
  obtain ⟨hU, hA, hC, hR⟩ := hV b hb
  refine ⟨fun σ => hU _, ?_, ?_, ?_⟩
  · intro σ τ hστ
    show b.test (fun i => σ i ∘ Equiv.swap h k) = b.test (fun i => τ i ∘ Equiv.swap h k)
    apply hA
    intro i hi x hx
    exact hστ i hi (Equiv.swap h k x) (Finset.mem_image_of_mem _ hx)
  · exact Finset.card_image_le.trans hC
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · exact hk
    · exact hh
    · exact hR y hy

public theorem TayFormSwap : Parisi.TayFormSwapStatement := by
  intro d L n v R c f h k hrep hh hk
  obtain ⟨F, hV, hW, hM, hF⟩ := hrep
  refine ⟨swapForm h k F, swapForm_valid h k F n R hV hh hk, ?_, ?_, ?_⟩
  · exact hW
  · rw [swapForm_mass]
    exact hM
  · rw [swapForm_value]
    subst hF
    rfl

end Parisi.TaylorExpansion.Proofs
