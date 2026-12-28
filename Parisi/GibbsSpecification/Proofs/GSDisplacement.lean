module
public import Parisi.GibbsSpecification.Statements.Coordinates

namespace Parisi.GibbsSpecification.Proofs

open Parisi

private theorem gsDisplacement_forward {V : Type} [AddCommGroup V] {d : Dim}
    (e : Axis d → V) (x y : V) :
    Sym2.mk x y ∈ Set.range (gsPair e) → y - x ∈ Set.range (gsSigned e) := by
  intro hmem
  obtain ⟨⟨v, i⟩, h⟩ := Set.mem_range.mp hmem
  simp only [gsPair] at h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  ·
    refine Set.mem_range.mpr ⟨(i, true), ?_⟩
    subst h1
    subst h2
    simp [gsSigned]
  ·
    refine Set.mem_range.mpr ⟨(i, false), ?_⟩
    subst h1
    subst h2
    simp [gsSigned]

private theorem gsDisplacement_backward {V : Type} [AddCommGroup V] {d : Dim}
    (e : Axis d → V) (x y : V) :
    y - x ∈ Set.range (gsSigned e) → Sym2.mk x y ∈ Set.range (gsPair e) := by
  intro hmem
  obtain ⟨⟨i, s⟩, h⟩ := Set.mem_range.mp hmem
  cases s
  ·
    have h' : -e i = y - x := by simpa [gsSigned] using h
    have h'' : e i = x - y := by
      rw [← neg_sub, ← h', neg_neg]
    have hx : x = y + e i := by
      rw [h'']
      abel
    refine Set.mem_range.mpr ⟨(y, i), ?_⟩
    simp only [gsPair]
    rw [hx]
    exact Sym2.eq_swap
  ·
    have h' : e i = y - x := by simpa [gsSigned] using h
    have hy : y = x + e i := by
      rw [h']
      abel
    refine Set.mem_range.mpr ⟨(x, i), ?_⟩
    simp only [gsPair]
    rw [hy]

public theorem GSDisplacement : Parisi.GSDisplacementStatement := by
  intro d V _ e x y
  exact ⟨gsDisplacement_forward e x y, gsDisplacement_backward e x y⟩

end Parisi.GibbsSpecification.Proofs
