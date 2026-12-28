module
public import Parisi.StarGeometry.Statements.Moments

namespace Parisi.StarGeometry.Proofs

private lemma sign_mul_self_one (b : Bool) : Parisi.sign b * Parisi.sign b = 1 := by
  cases b <;> norm_num [Parisi.sign]

private lemma pinned_apply {d : Dim} {L : Side} {B : Finset (Torus d L)}
    {σ : Parisi.Spatial.Config d L}
    (h : Parisi.sgPinned B σ) {z : Torus d L} (hz : z ∈ B) :
    σ 0 z = true ∧ σ 1 z = true := by
  have h0 : ∀ x ∈ B, σ 0 x = true := h.1
  have h1 : ∀ x ∈ B, σ 1 x = true := h.2
  exact ⟨h0 z hz, h1 z hz⟩

private lemma character_insert_of_notMem {d : Dim} {L : Side} {T : Finset (Torus d L)}
    {z : Torus d L} (σ : Spin (Torus d L)) (hz : z ∉ T) :
    Parisi.Spatial.character (insert z T) σ = Parisi.sign (σ z) * Parisi.Spatial.character T σ := by
  unfold Parisi.Spatial.character
  rw [Finset.prod_insert hz]

private lemma character_erase_mul {d : Dim} {L : Side} {T : Finset (Torus d L)}
    {z : Torus d L} (σ : Spin (Torus d L)) (hz : z ∈ T) :
    Parisi.Spatial.character T σ = Parisi.sign (σ z) * Parisi.Spatial.character (T.erase z) σ := by
  unfold Parisi.Spatial.character
  exact (Finset.mul_prod_erase T (fun w => Parisi.sign (σ w)) hz).symm

public theorem sgToggleValue : Parisi.sgToggleValueStatement := by
  unfold Parisi.sgToggleValueStatement
  intro d L B T z σ hσ
  by_cases hB : z ∈ B
  ·
    obtain ⟨h0, h1⟩ := pinned_apply hσ hB
    have hu : Parisi.u σ 0 1 z = 1 := by
      simp [Parisi.u, Parisi.sign, h0, h1]
    have hT : Parisi.sgToggle B T z = T := by
      unfold Parisi.sgToggle
      simp [hB]
    rw [hT, hu, one_mul]
  · by_cases hT : z ∈ T
    ·
      have hE : Parisi.sgToggle B T z = T.erase z := by
        unfold Parisi.sgToggle
        simp [hB, hT]
      unfold Parisi.sgPair
      rw [hE, character_erase_mul (σ 1) hT, character_erase_mul (σ 0) hT]
      have ha := sign_mul_self_one (σ 0 z)
      have hb := sign_mul_self_one (σ 1 z)
      simp only [Parisi.u]
      linear_combination
        (Parisi.Spatial.character (T.erase z) (σ 1) *
          Parisi.Spatial.character (T.erase z) (σ 0) * (Parisi.sign (σ 1 z) * Parisi.sign (σ 1 z))) * ha
        + (Parisi.Spatial.character (T.erase z) (σ 1) *
          Parisi.Spatial.character (T.erase z) (σ 0)) * hb
    ·
      have hI : Parisi.sgToggle B T z = insert z T := by
        unfold Parisi.sgToggle
        simp [hB, hT]
      unfold Parisi.sgPair
      rw [hI, character_insert_of_notMem (σ 1) hT, character_insert_of_notMem (σ 0) hT]
      simp only [Parisi.u]
      ring

end Parisi.StarGeometry.Proofs
