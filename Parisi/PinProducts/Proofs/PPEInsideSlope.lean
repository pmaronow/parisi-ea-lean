module
public import Parisi.PinProducts.Statements.Edges

namespace Parisi.PinProducts.Proofs

private lemma sign_force_mem {d : Parisi.Dim} {L : Parisi.Side} (B A : Finset (Parisi.Torus d L))
    (s : Parisi.Spin (Parisi.Torus d L)) {x : Parisi.Torus d L} (hx : x ∈ B) :
    Parisi.sign (Parisi.PP.force B A s x) = if x ∈ A then -1 else 1 := by
  by_cases h : x ∈ A <;> simp [Parisi.PP.force, Parisi.sign, hx, h]

private lemma delta_formula {d : Parisi.Dim} {L : Parisi.Side} (B A : Finset (Parisi.Torus d L))
    (s : Parisi.Spin (Parisi.Torus d L)) (c : Parisi.Features (Parisi.Torus d L))
    {x y : Parisi.Torus d L} (hc : c ∈ Parisi.Spatial.incident B) (hx : x ∈ B) (hy : y ∈ B)
    (hf : ∀ τ : Parisi.Spin (Parisi.Torus d L),
      Parisi.feature τ c = Parisi.sign (τ x) * Parisi.sign (τ y)) :
    Parisi.PP.delta B A s c =
      (if x ∈ A then -1 else 1) * (if y ∈ A then -1 else 1) - 1 := by
  have h1 : Parisi.feature (Parisi.PP.force B ∅ s) c = 1 := by
    rw [hf]
    simp [Parisi.PP.force, Parisi.sign, hx, hy]
  unfold Parisi.PP.delta
  simp only [hc, ↓reduceIte]
  rw [hf, h1, sign_force_mem B A s hx, sign_force_mem B A s hy]

private lemma mem_iff_of_cover {d : Parisi.Dim} {L : Parisi.Side} {j : ℕ}
    {D : Fin j → Finset (Parisi.Torus d L)} (hD : Parisi.PP.Cover (Parisi.PP.total D) D)
    {x : Parisi.Torus d L} {i : Fin j} (hi : x ∈ D i) (l : Fin j) :
    x ∈ D l ↔ l = i := by
  obtain ⟨-, hdisj, -⟩ := hD
  constructor
  · intro hl
    by_contra hne
    exact (Finset.disjoint_left.mp (hdisj l i hne)) hl hi
  · rintro rfl
    exact hi

private lemma sum_pair {j : ℕ} (i p : Fin j) :
    (∑ l, ((if l = i then (-1:ℝ) else 1) * (if l = p then -1 else 1) - 1)) =
      if i = p then 0 else -4 := by
  by_cases hip : i = p
  · rw [show (if i = p then (0:ℝ) else -4) = 0 by simp [hip]]
    apply Finset.sum_eq_zero
    intro l _
    rw [hip]
    split_ifs <;> norm_num
  · rw [show (if i = p then (0:ℝ) else -4) = -4 by simp [hip]]
    have h0 : ∀ l ∈ (Finset.univ : Finset (Fin j)), l ≠ i ∧ l ≠ p →
        (if l = i then (-1:ℝ) else 1) * (if l = p then -1 else 1) - 1 = 0 := by
      intro l _ hl
      simp [hl.1, hl.2]
    rw [Finset.sum_eq_add i p hip h0 (fun h => absurd (Finset.mem_univ i) h)
      (fun h => absurd (Finset.mem_univ p) h)]
    norm_num [hip, Ne.symm hip]

public theorem PPEInsideSlope : Parisi.PPEInsideSlopeStatement := by
  unfold Parisi.PPEInsideSlopeStatement
  intro d L B j D σ c x y hD hB hx hy hc hf
  obtain ⟨i, hxi⟩ : ∃ i, x ∈ D i := by simpa [Parisi.PP.total] using hx
  obtain ⟨p, hyp⟩ : ∃ p, y ∈ D p := by simpa [Parisi.PP.total] using hy
  have hxB : x ∈ B := hB hx
  have hyB : y ∈ B := hB hy
  have hxl : ∀ l, x ∈ D l ↔ l = i := fun l => mem_iff_of_cover hD hxi l
  have hyl : ∀ l, y ∈ D l ↔ l = p := fun l => mem_iff_of_cover hD hyp l
  have hT : Parisi.PP.E.Together D x y ↔ i = p := by
    constructor
    · rintro ⟨l, hxl', hyl'⟩
      exact ((hxl l).mp hxl').symm.trans ((hyl l).mp hyl')
    · intro h
      exact ⟨i, hxi, (hyl i).mpr h⟩
  have hslope : Parisi.PP.slope B D σ c =
      ∑ l, ((if l = i then (-1:ℝ) else 1) * (if l = p then -1 else 1) - 1) := by
    unfold Parisi.PP.slope
    refine Finset.sum_congr rfl fun l _ => ?_
    show Parisi.PP.delta B (D l) (σ l) c = _
    rw [delta_formula B (D l) (σ l) c hc hxB hyB hf]
    simp only [hxl l, hyl l]
  rw [hslope, sum_pair i p]
  simp [hT]

end Parisi.PinProducts.Proofs
