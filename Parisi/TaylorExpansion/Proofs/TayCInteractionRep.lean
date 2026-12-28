module
public import Parisi.TaylorExpansion.Statements.Correction

namespace Parisi.TaylorExpansion.Proofs

private theorem rep_of {d : Parisi.Dim} {L : Parisi.Side} (F : Parisi.Spatial.Form d L)
    (n v R : ℕ) (c : ℝ) (hv : F.Valid n R) (hw : F.width ≤ v) (hc : F.mass ≤ c) :
    Parisi.tayRep n v R c F.value := by
  unfold Parisi.tayRep
  exact ⟨F, hv, hw, hc, rfl⟩

private theorem interaction_eq {d : Parisi.Dim} {L : Parisi.Side} (N : Parisi.Spatial.Node d L)
    (F U : Parisi.Spatial.Form d L) (h : Parisi.Torus d L)
    (hU : ∀ σ x, U.value σ x = Parisi.Spatial.matrix N.chain σ true x (x+h)) :
    Parisi.tayCInteraction N F h true =
      fun σ x => F.value σ x * U.value σ x * N.input.value σ (x+h) := by
  funext σ x
  unfold Parisi.tayCInteraction
  rw [hU σ x]

public theorem TayCInteractionRep : Parisi.TayCInteractionRepStatement := by
  unfold Parisi.TayCInteractionRepStatement
  intro d L hchain hforms N A m n v R b s B F hpin h hh
  obtain ⟨hob, _, _, hFsmall, hwid, hlen_pos, _⟩ := hpin
  obtain ⟨_, _, _, _, _, _, hNOK, _, hlen4m, _, _⟩ := hob
  obtain ⟨hchainOK, hIsmall, _, _⟩ := hNOK
  obtain ⟨hF_valid, hF_mass⟩ := hFsmall
  obtain ⟨hI_valid, hI_mass⟩ := hIsmall
  unfold Parisi.Spatial.Node.width at hwid
  obtain ⟨_, hmain⟩ := hchain
  obtain ⟨_, _, hpos⟩ := hmain N.chain (b+b+s) n (2*R) hchainOK
  obtain ⟨_, hex⟩ := hpos hlen_pos
  obtain ⟨U, hUvalid, hUmass, hUwid, hUval⟩ := hex h
  obtain ⟨weak, _, _, _, hmul, _, hmove, _, _⟩ := hforms

  have hF0 := rep_of F n F.width R F.mass hF_valid le_rfl le_rfl
  have hF1 := weak n F.width R (n+4*m) F.width (8*R+4*m+3) F.mass 1 F.value hF0
    (by omega) le_rfl (by omega) hF_mass

  have hU0 := rep_of U n (Parisi.Spatial.chainWidth N.chain) (Parisi.Spatial.len N.chain + 2*R)
    ((2:ℝ)^(Parisi.Spatial.len N.chain) / d.val) hUvalid hUwid hUmass
  have hU1 := weak n (Parisi.Spatial.chainWidth N.chain) (Parisi.Spatial.len N.chain + 2*R)
    (n+4*m) (Parisi.Spatial.chainWidth N.chain) (8*R+4*m+3)
    ((2:ℝ)^(Parisi.Spatial.len N.chain) / d.val) ((2:ℝ)^(Parisi.Spatial.len N.chain) / d.val)
    U.value hU0 (by omega) le_rfl (by omega) le_rfl

  have hI0 := rep_of N.input n N.input.width (2*R) 1 hI_valid le_rfl hI_mass
  have hI1 := hmove n N.input.width (2*R) 1 N.input.value h hI0
  have hI2 := weak n N.input.width (2*R + Parisi.Spatial.radius h) (n+4*m) N.input.width
    (8*R+4*m+3) 1 1 _ hI1 (by omega) le_rfl (by omega) le_rfl

  have hP1 := hmul (n+4*m) F.width (Parisi.Spatial.chainWidth N.chain) (8*R+4*m+3) _ _
    F.value U.value hF1 hU1
  have hP2 := hmul (n+4*m) (F.width + Parisi.Spatial.chainWidth N.chain) N.input.width
    (8*R+4*m+3) _ _ _ _ hP1 hI2

  have hfin := weak (n+4*m) (F.width + Parisi.Spatial.chainWidth N.chain + N.input.width)
    (8*R+4*m+3) (n+4*m) v (8*R+4*m+3) _ ((2:ℝ)^(Parisi.Spatial.len N.chain) / d.val) _ hP2
    le_rfl (by omega) le_rfl (le_of_eq (by ring))
  have heq := interaction_eq N F U h hUval
  rw [heq]
  exact hfin

end Parisi.TaylorExpansion.Proofs
