module
public import Parisi.ComparisonRecursion.Statements.Words

namespace Parisi.ComparisonRecursion.Proofs

open Parisi.Spatial

private def scaleForm {d : Dim} {L : Side} (c : ℝ) (G : Form d L) : Form d L :=
  { width := G.width
    atoms := G.atoms.map (fun A =>
      ({ scalar := c * A.scalar, offsets := A.offsets, test := A.test } : Atom d L)) }

private theorem mass_scale_list {d : Dim} {L : Side} (c : ℝ) (hc : 0 ≤ c)
    (l : List (Atom d L)) :
    ((l.map (fun A =>
        ({ scalar := c * A.scalar, offsets := A.offsets, test := A.test } : Atom d L))).map
      (fun A => |A.scalar|)).sum
      = c * (l.map (fun A => |A.scalar|)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, abs_mul, abs_of_nonneg hc, mul_add]

private theorem value_scale_list {d : Dim} {L : Side} (c : ℝ) (σ : Config d L)
    (x : Torus d L) (l : List (Atom d L)) :
    ((l.map (fun A =>
        ({ scalar := c * A.scalar, offsets := A.offsets, test := A.test } : Atom d L))).map
      (fun a => a.scalar * a.test (move σ x))).sum
      = c * (l.map (fun a => a.scalar * a.test (move σ x))).sum := by
  induction l with
  | nil => simp
  | cons x' xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add, mul_assoc]

private theorem scaleForm_mass {d : Dim} {L : Side} (c : ℝ) (hc : 0 ≤ c) (G : Form d L) :
    (scaleForm c G).mass = c * G.mass :=
  mass_scale_list c hc G.atoms

private theorem scaleForm_value {d : Dim} {L : Side} (c : ℝ) (G : Form d L)
    (σ : Config d L) (x : Torus d L) :
    (scaleForm c G).value σ x = c * G.value σ x :=
  value_scale_list c σ x G.atoms

private theorem scaleForm_valid {d : Dim} {L : Side} (c : ℝ) (G : Form d L) (n R : ℕ)
    (hV : G.Valid n R) : (scaleForm c G).Valid n R := by
  intro A hA
  simp only [scaleForm, List.mem_map] at hA
  obtain ⟨A0, hA0, rfl⟩ := hA
  exact hV A0 hA0

public theorem CRRepUnit : Parisi.CRRepUnitStatement := by
  unfold Parisi.CRRepUnitStatement
  intro d L n v R a F ha hF
  obtain ⟨G, hV, hW, hM, hE⟩ := hF
  have hinv : (0:ℝ) ≤ a⁻¹ := (inv_pos.mpr ha).le
  have hle : a⁻¹ * G.mass ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hM hinv
    rwa [inv_mul_cancel₀ ha.ne'] at h
  have hS : (scaleForm a⁻¹ G).Small n R := by
    unfold Parisi.Spatial.Form.Small
    exact ⟨scaleForm_valid a⁻¹ G n R hV, (scaleForm_mass a⁻¹ hinv G).le.trans hle⟩
  refine ⟨scaleForm a⁻¹ G, hS, hW, ?_⟩
  intro σ
  rw [scaleForm_value, ← hE σ, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

end Parisi.ComparisonRecursion.Proofs
