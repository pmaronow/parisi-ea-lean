module
public import Parisi.ColumnSwap.Statements.Local

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial Parisi.ColumnSwap

private def shiftAtom {d : Dim} {L : Side} (h : Torus d L)
    (a : Parisi.Spatial.Atom d L) : Parisi.Spatial.Atom d L :=
  { scalar := a.scalar
    offsets := a.offsets.image (fun w => h + w)
    test := fun τ => a.test (move τ h) }

private def shiftForm {d : Dim} {L : Side} (h : Torus d L)
    (ψ : Parisi.Spatial.Form d L) : Parisi.Spatial.Form d L :=
  { width := ψ.width, atoms := ψ.atoms.map (shiftAtom h) }

private theorem move_move {d : Dim} {L : Side} (h z : Torus d L) (σ : Config d L) :
    move (move σ z) h = move σ (z + h) := by
  funext i w
  simp only [move, add_assoc]

private theorem radius_add_le {d : Dim} {L : Side} (hD : distOK d L) (h w : Torus d L) :
    radius (h + w) ≤ radius h + radius w := by
  obtain ⟨hG, hT⟩ := hD
  obtain ⟨-, -, htri, -⟩ := hG
  have tri := htri 0 h (h + w)
  have tr := hT 0 w h
  rw [zero_add, add_comm w h] at tr
  rw [tr] at tri
  exact tri

private theorem shiftAtom_good {d : Dim} {L : Side} (hD : distOK d L) (h : Torus d L)
    (n R : ℕ) (hh : radius h ≤ 6 * R) (ψ : Parisi.Spatial.Form d L)
    (hψ : ψ.Valid n (2 * R)) (b : Parisi.Spatial.Atom d L) (hb : b ∈ ψ.atoms) :
    UnitTest (shiftAtom h b).test ∧ AtSites n (shiftAtom h b).offsets (shiftAtom h b).test ∧
      (shiftAtom h b).offsets.card ≤ ψ.width ∧
      ∀ x ∈ (shiftAtom h b).offsets, radius x ≤ 8 * R := by
  obtain ⟨hU, hAt, hcard, hrad⟩ := hψ b hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro τ
    exact hU (move τ h)
  · intro σ τ hστ
    exact hAt (move σ h) (move τ h) (fun i hi x hx =>
      hστ i hi (h + x) (Finset.mem_image_of_mem (fun w => h + w) hx))
  · exact Finset.card_image_le.trans hcard
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    show radius (h + w) ≤ 8 * R
    have h1 := radius_add_le hD h w
    have h2 := hrad w hw
    omega

private theorem shiftForm_mass {d : Dim} {L : Side} (h : Torus d L)
    (ψ : Parisi.Spatial.Form d L) : (shiftForm h ψ).mass = ψ.mass := by
  simp [Parisi.Spatial.Form.mass, shiftForm, shiftAtom, List.map_map, Function.comp_def]

private theorem shiftForm_value {d : Dim} {L : Side} (h : Torus d L)
    (ψ : Parisi.Spatial.Form d L) :
    (shiftForm h ψ).value = fun σ z => ψ.value σ (z + h) := by
  funext σ z
  simp only [Parisi.Spatial.Form.value, shiftForm, shiftAtom, List.map_map,
    Function.comp_def, move_move]

public theorem csTranslatedForm : Parisi.csTranslatedFormStatement := by
  unfold Parisi.csTranslatedFormStatement
  intro d L hD h n R m ψ hh hψ
  unfold Rep
  refine ⟨shiftForm h ψ, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have ha' : a ∈ ψ.atoms.map (shiftAtom h) := ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha'
    obtain ⟨hU, hAt, hcard, hrad⟩ := shiftAtom_good hD h n R hh ψ hψ.1 b hb
    refine ⟨hU, hAt, hcard, fun x hx => ?_⟩
    have := hrad x hx
    unfold localRad
    omega
  · exact le_rfl
  · rw [shiftForm_mass]
    exact hψ.2
  · exact shiftForm_value h ψ

end Parisi.ColumnSwap.Proofs
