module
public import Parisi.LocalChain.Statements.Forms

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial

private theorem lcPull_mass_eq {d : Dim} {L : Side} (p : Torus d L → Torus d L)
    (F : Form d L) : (lcPull p F).mass = F.mass := by
  unfold lcPull Form.mass
  simp [List.map_map, Function.comp_def]

private theorem lcPull_value_eq {d : Dim} {L : Side} (p : Torus d L → Torus d L)
    (F : Form d L) (σ : Config d L) (x : Torus d L) :
    (lcPull p F).value σ x =
      (F.atoms.map fun a => a.scalar * a.test (fun i z => σ i (x + p z))).sum := by
  unfold lcPull Form.value
  simp [List.map_map, Function.comp_def, move]

private theorem lcPull_valid_of {d : Dim} {L : Side} (p : Torus d L → Torus d L)
    (F : Form d L) (n R S : ℕ) (hF : F.Valid n R)
    (hp : ∀ z, radius z ≤ R → radius (p z) ≤ S) :
    (lcPull p F).Valid n S := by
  intro a ha
  unfold lcPull at ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  obtain ⟨hU, hA, hc, hr⟩ := hF b hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ
    exact hU (fun i z => σ i (p z))
  · intro σ τ hστ
    apply hA
    intro i hi z hz
    exact hστ i hi (p z) (Finset.mem_image_of_mem p hz)
  · exact Finset.card_image_le.trans hc
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    exact hp z (hr z hz)

private theorem LCFormPull_proof : Parisi.LCFormPullStatement := by
  intro d L F p
  refine ⟨lcPull_mass_eq p F, fun σ x => lcPull_value_eq p F σ x, ?_⟩
  intro n R S hF hp
  exact lcPull_valid_of p F n R S hF hp

public theorem LCFormPull : Parisi.LCFormPullStatement := LCFormPull_proof

end Parisi.LocalChain.Proofs

public theorem Parisi.LCFormPull : Parisi.LCFormPullStatement :=
  Parisi.LocalChain.Proofs.LCFormPull
