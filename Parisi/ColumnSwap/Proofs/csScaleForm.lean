module
public import Parisi.ColumnSwap.Statements.Local

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private def scaleAtom (c : ℝ) (a : Atom d L) : Atom d L :=
  { a with scalar := c * a.scalar }

private def scaleForm (c : ℝ) (U : Form d L) : Form d L :=
  { width := U.width, atoms := U.atoms.map (scaleAtom c) }

private lemma sum_map_const_mul {α : Type*} (c : ℝ) (l : List α) (f : α → ℝ) :
    (l.map (fun a => c * f a)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

private lemma scaleForm_width (c : ℝ) (U : Form d L) :
    (scaleForm c U).width = U.width := rfl

private lemma scaleForm_valid (n R : ℕ) (c : ℝ) (U : Form d L) (h : U.Valid n R) :
    (scaleForm c U).Valid n R := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact h b hb

private lemma scaleForm_value (c : ℝ) (U : Form d L) (σ : Config d L) (x : Torus d L) :
    (scaleForm c U).value σ x = c * U.value σ x := by
  unfold Form.value
  simp only [scaleForm, List.map_map, Function.comp_def, scaleAtom, mul_assoc]
  exact sum_map_const_mul c U.atoms (fun a => a.scalar * a.test (move σ x))

private lemma scaleForm_mass (c : ℝ) (U : Form d L) :
    (scaleForm c U).mass = |c| * U.mass := by
  unfold Form.mass
  simp only [scaleForm, List.map_map, Function.comp_def, scaleAtom, abs_mul]
  exact sum_map_const_mul |c| U.atoms (fun a => |a.scalar|)

public theorem csScaleForm : Parisi.csScaleFormStatement := by
  intro d L n R U c hU
  exact ⟨scaleForm c U, scaleForm_valid n R c U hU, scaleForm_width c U,
    scaleForm_mass c U, fun σ x => scaleForm_value c U σ x⟩

end Parisi.ColumnSwap.Proofs
