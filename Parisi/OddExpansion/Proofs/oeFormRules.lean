module
public import Parisi.OddExpansion.Statements.Blend

namespace Parisi.OddExpansion.Proofs

private theorem scale_mass_sum {d : Parisi.Dim} {L : Parisi.Side} (a : ℝ) :
    ∀ l : List (Parisi.Spatial.Atom d L),
      ((l.map (fun z => {z with scalar := a * z.scalar})).map (fun z => |z.scalar|)).sum
        = |a| * (l.map (fun z => |z.scalar|)).sum
  | [] => by simp
  | z :: zs => by
    simp only [List.map_cons, List.sum_cons, abs_mul, mul_add, scale_mass_sum a zs]

private theorem scale_value_sum {d : Parisi.Dim} {L : Parisi.Side} (a : ℝ)
    (σ : Parisi.Spatial.Config d L) (x : Parisi.Torus d L) :
    ∀ l : List (Parisi.Spatial.Atom d L),
      ((l.map (fun z => {z with scalar := a * z.scalar})).map
          (fun z => z.scalar * z.test (Parisi.Spatial.move σ x))).sum
        = a * (l.map (fun z => z.scalar * z.test (Parisi.Spatial.move σ x))).sum
  | [] => by simp
  | z :: zs => by
    simp only [List.map_cons, List.sum_cons, scale_value_sum a σ x zs, mul_add]
    ring

public theorem oeFormRules : Parisi.oeFormRulesStatement := by
  unfold Parisi.oeFormRulesStatement
  intro d L a b U V
  simp only [Parisi.oeFormRules]
  refine ⟨?_, ?_, ?_⟩
  · unfold Parisi.Spatial.Form.mass
    simp only [Parisi.oeMixForm, Parisi.oeScaleAtoms, List.map_append, List.sum_append]
    rw [scale_mass_sum a U.atoms, scale_mass_sum b V.atoms]
  · intro σ x
    simp only [Parisi.Spatial.Form.value, Parisi.oeMixForm, Parisi.oeScaleAtoms,
      List.map_append, List.sum_append]
    rw [scale_value_sum a σ x U.atoms, scale_value_sum b σ x V.atoms]
  · intro n R hU hV
    unfold Parisi.Spatial.Form.Valid at hU hV ⊢
    intro z hz
    have hz' : z ∈ Parisi.oeScaleAtoms a U ++ Parisi.oeScaleAtoms b V := hz
    rcases List.mem_append.mp hz' with h | h
    · simp only [Parisi.oeScaleAtoms, List.mem_map] at h
      obtain ⟨y, hy, rfl⟩ := h
      obtain ⟨h1, h2, h3, h4⟩ := hU y hy
      exact ⟨h1, h2, le_trans h3 (le_max_left _ _), h4⟩
    · simp only [Parisi.oeScaleAtoms, List.mem_map] at h
      obtain ⟨y, hy, rfl⟩ := h
      obtain ⟨h1, h2, h3, h4⟩ := hV y hy
      exact ⟨h1, h2, le_trans h3 (le_max_right _ _), h4⟩

end Parisi.OddExpansion.Proofs
