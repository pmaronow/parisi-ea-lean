module
public import Parisi.ComparisonRecursion.Statements.Words

namespace Parisi.ComparisonRecursion.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private noncomputable def crLinForm (F G : Form d L) (t : ℝ) : Form d L where
  width := max F.width G.width
  atoms := F.atoms ++ G.atoms.map (fun a => { a with scalar := t * a.scalar })

private theorem crLinForm_valid {F G : Form d L} {n R : ℕ} {t : ℝ}
    (hF : F.Valid n R) (hG : G.Valid n R) : (crLinForm F G t).Valid n R := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · obtain ⟨h1, h2, h3, h4⟩ := hF a h
    exact ⟨h1, h2, le_trans h3 (le_max_left _ _), h4⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    obtain ⟨h1, h2, h3, h4⟩ := hG b hb
    exact ⟨h1, h2, le_trans h3 (le_max_right _ _), h4⟩

private theorem crAbs_scaled_sum (l : List (Atom d L)) (t : ℝ) :
    ((l.map (fun a => { a with scalar := t * a.scalar })).map (fun a => |a.scalar|)).sum
      = |t| * (l.map (fun a => |a.scalar|)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, abs_mul, mul_add]

private theorem crLinForm_mass (F G : Form d L) (t : ℝ) :
    (crLinForm F G t).mass = F.mass + |t| * G.mass := by
  unfold Form.mass crLinForm
  simp only [List.map_append, List.sum_append]
  rw [crAbs_scaled_sum]

private theorem crScaled_value_sum (l : List (Atom d L)) (t : ℝ) (σ : Config d L)
    (x : Torus d L) :
    ((l.map (fun a => { a with scalar := t * a.scalar })).map
        (fun a => a.scalar * a.test (move σ x))).sum
      = t * (l.map (fun a => a.scalar * a.test (move σ x))).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add]
    ring

private theorem crLinForm_value (F G : Form d L) (t : ℝ) (σ : Config d L) :
    (crLinForm F G t).value σ 0 = F.value σ 0 + t * G.value σ 0 := by
  unfold Form.value crLinForm
  simp only [List.map_append, List.sum_append]
  rw [crScaled_value_sum]

public theorem CRRepLinear : Parisi.CRRepLinearStatement := by
  intro d L n v R F G a b t hF hG
  unfold Parisi.crRep at hF hG ⊢
  obtain ⟨F', hFv, hFw, hFm, hFval⟩ := hF
  obtain ⟨G', hGv, hGw, hGm, hGval⟩ := hG
  refine ⟨crLinForm F' G' t, crLinForm_valid hFv hGv, ?_, ?_, ?_⟩
  · exact max_le hFw hGw
  · rw [crLinForm_mass]
    exact add_le_add hFm (mul_le_mul_of_nonneg_left hGm (abs_nonneg t))
  · intro σ
    rw [crLinForm_value, hFval, hGval]

end Parisi.ComparisonRecursion.Proofs
