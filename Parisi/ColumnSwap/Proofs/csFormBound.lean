module
public import Parisi.ColumnSwap.Statements.Local

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial

private theorem csAtom_first {d : Parisi.Dim} {L : Parisi.Side} {n : ℕ}
    {σ τ : Parisi.Spatial.Config d L} (h : ∀ i < n, σ i = τ i) (x : Parisi.Torus d L)
    (a : Parisi.Spatial.Atom d L) (ha : Parisi.Spatial.AtSites n a.offsets a.test) :
    a.test (Parisi.Spatial.move σ x) = a.test (Parisi.Spatial.move τ x) := by
  unfold Parisi.Spatial.AtSites at ha
  exact ha (Parisi.Spatial.move σ x) (Parisi.Spatial.move τ x)
    (fun i hi z _ => by
      show σ i (x + z) = τ i (x + z)
      rw [h i hi])

private theorem csValue_first {d : Parisi.Dim} {L : Parisi.Side} {n : ℕ}
    (F : Parisi.Spatial.Form d L)
    (hF : ∀ a ∈ F.atoms, Parisi.Spatial.AtSites n a.offsets a.test)
    {σ τ : Parisi.Spatial.Config d L} (h : ∀ i < n, σ i = τ i) (x : Parisi.Torus d L) :
    F.value σ x = F.value τ x := by
  unfold Parisi.Spatial.Form.value
  congr 1
  apply List.map_congr_left
  intro a ha
  simp only [csAtom_first h x a (hF a ha)]

private theorem csAbs_sum_le {d : Parisi.Dim} {L : Parisi.Side} (l : List (Parisi.Spatial.Atom d L)) :
    (∀ a ∈ l, Parisi.Spatial.UnitTest a.test) →
    ∀ (σ : Parisi.Spatial.Config d L) (x : Parisi.Torus d L),
      |(l.map fun a => a.scalar * a.test (Parisi.Spatial.move σ x)).sum| ≤
        (l.map fun a => |a.scalar|).sum := by
  induction l with
  | nil =>
    intro _ σ x
    simp
  | cons a l ih =>
    intro h σ x
    have hu : ∀ τ, |a.test τ| ≤ 1 := h a (List.mem_cons_self)
    have hl := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) σ x
    have h1 : |a.scalar * a.test (Parisi.Spatial.move σ x)| ≤ |a.scalar| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hu _)
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add h1 hl)

private theorem csMass_nonneg {d : Parisi.Dim} {L : Parisi.Side} (F : Parisi.Spatial.Form d L) :
    0 ≤ F.mass := by
  unfold Parisi.Spatial.Form.mass
  apply List.sum_nonneg
  intro y hy
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hy
  exact abs_nonneg _

private theorem csValue_abs_le {d : Parisi.Dim} {L : Parisi.Side} (F : Parisi.Spatial.Form d L)
    (hF : ∀ a ∈ F.atoms, Parisi.Spatial.UnitTest a.test)
    (σ : Parisi.Spatial.Config d L) (x : Parisi.Torus d L) :
    |F.value σ x| ≤ F.mass :=
  csAbs_sum_le F.atoms hF σ x

public theorem csFormBound : Parisi.csFormBoundStatement := by
  unfold Parisi.csFormBoundStatement
  intro d L n R U hU
  have hU1 : ∀ a ∈ U.atoms, Parisi.Spatial.UnitTest a.test := fun a ha => (hU a ha).1
  have hF : ∀ a ∈ U.atoms, Parisi.Spatial.AtSites n a.offsets a.test :=
    fun a ha => (hU a ha).2.1
  refine ⟨csMass_nonneg U, fun σ z => csValue_abs_le U hU1 σ z, ?_⟩
  unfold Parisi.Spatial.FieldFirst Parisi.Spatial.First
  intro x σ τ h
  exact csValue_first U hF h x

end Parisi.ColumnSwap.Proofs
