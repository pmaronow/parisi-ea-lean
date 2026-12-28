module
public import Parisi.GrowingComparison.Statements.Root

namespace Parisi.GrowingComparison.Proofs

variable {d : Parisi.Dim} {L : Parisi.Side}

private lemma gcf_unit_u (σ : ℕ → Parisi.Spin (Parisi.Torus d L)) (z : Parisi.Torus d L) :
    |Parisi.u σ 0 1 z| ≤ 1 := by
  unfold Parisi.u Parisi.sign
  split_ifs <;> norm_num

private lemma gcf_atSites (z : Parisi.Torus d L) :
    Parisi.Spatial.AtSites 2 {z} (fun σ => Parisi.u σ 0 1 z) := by
  intro σ τ h
  have h0 := h 0 (by norm_num) z (Finset.mem_singleton_self z)
  have h1 := h 1 (by norm_num) z (Finset.mem_singleton_self z)
  simp only [Parisi.u, h0, h1]

private lemma gcf_atom_ok (s : ℝ) (z : Parisi.Torus d L) (hz : Parisi.Spatial.radius z ≤ 2) :
    Parisi.Spatial.UnitTest (Parisi.gcAtom s z).test ∧
      Parisi.Spatial.AtSites 2 (Parisi.gcAtom s z).offsets (Parisi.gcAtom s z).test ∧
      (Parisi.gcAtom s z).offsets.card ≤ 1 ∧
      ∀ x ∈ (Parisi.gcAtom s z).offsets, Parisi.Spatial.radius x ≤ 2 := by
  refine ⟨?_, gcf_atSites z, ?_, ?_⟩
  · unfold Parisi.Spatial.UnitTest
    intro σ
    exact gcf_unit_u σ z
  · simp [Parisi.gcAtom]
  · intro x hx
    simp only [Parisi.gcAtom, Finset.mem_singleton] at hx
    rw [hx]
    exact hz

private lemma gcf_valid (A B : Finset (Parisi.Torus d L)) (t : ℝ)
    (hA : ∀ z ∈ A, Parisi.Spatial.radius z ≤ 2) (hB : ∀ z ∈ B, Parisi.Spatial.radius z ≤ 2) :
    (Parisi.gcDiffForm A B t).Valid 2 2 := by
  unfold Parisi.Spatial.Form.Valid
  intro a ha
  simp only [Parisi.gcDiffForm, List.mem_append, List.mem_map, Finset.mem_toList] at ha
  rcases ha with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
  · exact gcf_atom_ok t z (hA z hz)
  · exact gcf_atom_ok (-t) z (hB z hz)

private lemma gcf_mass (A B : Finset (Parisi.Torus d L)) (t : ℝ) :
    (Parisi.gcDiffForm A B t).mass = ((A.card : ℝ) + B.card) * |t| := by
  unfold Parisi.Spatial.Form.mass Parisi.gcDiffForm
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def,
    Finset.sum_map_toList, Parisi.gcAtom, abs_neg, Finset.sum_const, nsmul_eq_mul]
  ring

public theorem gcFormSmall : Parisi.gcFormSmallStatement := by
  unfold Parisi.gcFormSmallStatement
  intro d L A B t hA hB hmass
  unfold Parisi.Spatial.Form.Small
  refine ⟨gcf_valid A B t hA hB, ?_⟩
  rw [gcf_mass]
  exact hmass

end Parisi.GrowingComparison.Proofs
