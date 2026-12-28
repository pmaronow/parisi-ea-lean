module
public import Parisi.LocalChain.Statements.Forms

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem lcNormalize_mass_le_one (F : Parisi.Spatial.Form d L)
    (hmass : 0 ≤ F.mass) (hM : (Parisi.lcScale F.mass⁻¹ F).mass = |F.mass⁻¹| * F.mass) :
    (Parisi.lcNormalize F).mass ≤ 1 := by
  have hM' : (Parisi.lcNormalize F).mass = |F.mass⁻¹| * F.mass := hM
  rw [hM']
  rcases eq_or_ne F.mass 0 with h0 | h0
  · rw [h0]
    simp
  · rw [abs_of_nonneg (inv_nonneg.mpr hmass)]
    exact le_of_eq (inv_mul_cancel₀ h0)

private theorem form_mass_nonneg (F : Parisi.Spatial.Form d L) : 0 ≤ F.mass := by
  unfold Parisi.Spatial.Form.mass
  apply List.sum_nonneg
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  exact abs_nonneg _

private theorem lcNormalize_value_eq (hB : Parisi.LCFormBoundStatement)
    (F : Parisi.Spatial.Form d L) (n R : ℕ) (hF : F.Valid n R) (σ : Parisi.Spatial.Config d L)
    (x : Torus d L)
    (hv : (Parisi.lcNormalize F).value σ x = F.mass⁻¹ * F.value σ x) :
    F.value σ x = F.mass * (Parisi.lcNormalize F).value σ x := by
  rw [hv]
  rcases eq_or_ne F.mass 0 with h0 | h0
  · have hb := hB F n R hF σ x
    rw [h0] at hb
    have hz : F.value σ x = 0 := abs_nonpos_iff.mp hb
    rw [h0, zero_mul]
    exact hz
  · rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]

public theorem LCFormNormalizeStep : Parisi.LCFormNormalizeStepStatement := by
  intro hB hS d L F n R hF
  obtain ⟨hV, hM, hVal⟩ := hS F.mass⁻¹ F
  have hmass : 0 ≤ F.mass := form_mass_nonneg F
  refine ⟨?_, ?_⟩
  · unfold Parisi.Spatial.Form.Small
    refine ⟨hV n R hF, ?_⟩
    exact lcNormalize_mass_le_one F hmass hM
  · intro σ x
    have hv : (Parisi.lcNormalize F).value σ x = F.mass⁻¹ * F.value σ x := hVal σ x
    exact lcNormalize_value_eq hB F n R hF σ x hv

public theorem _root_.Parisi.LCFormNormalizeStep : Parisi.LCFormNormalizeStepStatement :=
  Parisi.LocalChain.Proofs.LCFormNormalizeStep

end Parisi.LocalChain.Proofs
