module
public import Parisi.LocalChain.Statements.Forms

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

private theorem lcScale_valid {d : Dim} {L : Side} (c : ℝ) (F : Form d L) (n R : ℕ)
    (h : F.Valid n R) : (lcScale c F).Valid n R := by
  intro a ha
  have ha' : a ∈ F.atoms.map fun b => { b with scalar := c * b.scalar } := ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha'
  exact h b hb

private theorem lcScale_mass {d : Dim} {L : Side} (c : ℝ) (F : Form d L) :
    (lcScale c F).mass = |c| * F.mass := by
  unfold Form.mass lcScale
  simp only [List.map_map, Function.comp_def, abs_mul, List.sum_map_mul_left]

private theorem lcScale_value {d : Dim} {L : Side} (c : ℝ) (F : Form d L)
    (σ : Config d L) (x : Torus d L) :
    (lcScale c F).value σ x = c * F.value σ x := by
  unfold Form.value lcScale
  simp only [List.map_map, Function.comp_def, mul_assoc, List.sum_map_mul_left]

public theorem LCFormScale : Parisi.LCFormScaleStatement := by
  unfold LCFormScaleStatement
  intro d L c F
  exact ⟨fun n R h => lcScale_valid c F n R h, lcScale_mass c F,
    fun σ x => lcScale_value c F σ x⟩

end Parisi.LocalChain.Proofs

public theorem Parisi.LCFormScale : Parisi.LCFormScaleStatement :=
  Parisi.LocalChain.Proofs.LCFormScale
