module
public import Parisi.TaylorExpansion.Statements.Forms

namespace Parisi.TaylorExpansion.Proofs

private def scaleForm {d : Parisi.Dim} {L : Parisi.Side} (a : ℝ)
    (F : Parisi.Spatial.Form d L) : Parisi.Spatial.Form d L :=
  { width := F.width, atoms := F.atoms.map (fun t => { t with scalar := a * t.scalar }) }

private theorem scaleForm_valid {d : Parisi.Dim} {L : Parisi.Side} (a : ℝ)
    (F : Parisi.Spatial.Form d L) (n R : ℕ) (h : F.Valid n R) :
    (scaleForm a F).Valid n R := by
  unfold Parisi.Spatial.Form.Valid at h ⊢
  intro t ht
  rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
  exact h s hs

private theorem scaleForm_width {d : Parisi.Dim} {L : Parisi.Side} (a : ℝ)
    (F : Parisi.Spatial.Form d L) : (scaleForm a F).width = F.width := rfl

private theorem scaleForm_mass {d : Parisi.Dim} {L : Parisi.Side} (a : ℝ)
    (F : Parisi.Spatial.Form d L) : (scaleForm a F).mass = |a| * F.mass := by
  unfold Parisi.Spatial.Form.mass scaleForm
  simp only [List.map_map, Function.comp_def, abs_mul, List.sum_map_mul_left]

private theorem scaleForm_value {d : Parisi.Dim} {L : Parisi.Side} (a : ℝ)
    (F : Parisi.Spatial.Form d L) :
    (scaleForm a F).value = fun σ x => a * F.value σ x := by
  funext σ x
  unfold Parisi.Spatial.Form.value scaleForm
  simp only [List.map_map, Function.comp_def, mul_assoc, List.sum_map_mul_left]

public theorem TayFormScale : Parisi.TayFormScaleStatement := by
  intro d L n v R c a f h
  unfold Parisi.tayRep at h ⊢
  obtain ⟨F, hV, hW, hM, hF⟩ := h
  refine ⟨scaleForm a F, scaleForm_valid a F n R hV, ?_, ?_, ?_⟩
  · rw [scaleForm_width]
    exact hW
  · rw [scaleForm_mass]
    exact mul_le_mul_of_nonneg_left hM (abs_nonneg a)
  · rw [scaleForm_value, ← hF]

end Parisi.TaylorExpansion.Proofs
