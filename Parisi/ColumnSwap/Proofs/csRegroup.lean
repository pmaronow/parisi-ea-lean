module
public import Parisi.ColumnSwap.Statements.Local

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial Parisi.ColumnSwap

private theorem list_sum_map_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map f).sum - (l.map g).sum = (l.map fun a => f a - g a).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    ring

private theorem list_sum_mul_right {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map f).sum * c = (l.map fun a => f a * c).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [add_mul, ih]

private theorem finset_sum_list_map {α β : Type*} (s : Finset β) (l : List α)
    (F : α → β → ℝ) :
    ∑ h ∈ s, (l.map fun a => F a h).sum = (l.map fun a => ∑ h ∈ s, F a h).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Finset.sum_add_distrib, ih]

private theorem point_eq {d : Dim} {L : Side} (C : Form d L) (Q : Chain d L)
    (ψ : Form d L) (b s : Torus d L) (σ : Config d L) (z h : Torus d L) :
    deltaMat C.value b s σ (shifted Q b s σ true) z (z+h) * ψ.value σ (z+h) =
      (C.atoms.map fun a => term Q ψ b s a h σ z).sum := by
  have hdiff : C.value σ z - C.value (turn b s (z+h) σ) z =
      (C.atoms.map fun a => atomDiff b s h a σ z).sum := by
    unfold Form.value atomDiff
    simp only [mul_sub]
    exact list_sum_map_sub _ _ _
  unfold deltaMat term
  rw [hdiff, list_sum_mul_right, list_sum_mul_right]

public theorem csRegroup : Parisi.csRegroupStatement := by
  unfold Parisi.csRegroupStatement
  intro hOff hAtom
  unfold Parisi.csOffsetsStatement at hOff
  unfold Parisi.csAtomChangeStatement at hAtom
  intro d L C Q ψ b s n R hV
  funext σ z

  have hreindex : action C Q ψ b s true σ z =
      ∑ h : Torus d L, deltaMat C.value b s σ (shifted Q b s σ true) z (z+h) * ψ.value σ (z+h) :=
    (Equiv.sum_comp (Equiv.addLeft z)
      (fun y => deltaMat C.value b s σ (shifted Q b s σ true) z y * ψ.value σ y)).symm

  have hzero : ∀ a ∈ C.atoms, ∀ h : Torus d L, h ∉ offsets b s a.offsets →
      term Q ψ b s a h σ z = 0 := by
    intro a ha h hn
    have hA : atomDiff b s h a σ z = 0 := by
      have e : a.test (move σ z) = a.test (move (turn b s (z+h) σ) z) := by
        apply hAtom n a b s z (z+h) σ (hV a ha).2.1
        · rw [show z + h - z + b = h + b by abel]
          intro hc
          exact hn (((hOff b s a.offsets).2 h).mpr (Or.inl hc))
        · rw [show z + h - z + b + s = h + b + s by abel]
          intro hc
          exact hn (((hOff b s a.offsets).2 h).mpr (Or.inr hc))
      unfold atomDiff
      rw [e, sub_self, mul_zero]
    unfold term
    rw [hA, zero_mul, zero_mul]
  rw [hreindex]
  have hpt : ∀ h : Torus d L,
      deltaMat C.value b s σ (shifted Q b s σ true) z (z+h) * ψ.value σ (z+h) =
        (C.atoms.map fun a => term Q ψ b s a h σ z).sum :=
    fun h => point_eq C Q ψ b s σ z h
  simp only [hpt]
  refine (finset_sum_list_map Finset.univ C.atoms (fun a h => term Q ψ b s a h σ z)).trans ?_
  congr 1
  apply List.map_congr_left
  intro a ha
  unfold groupTerm
  exact (Finset.sum_subset (Finset.subset_univ _)
    fun h _ hn => hzero a ha h hn).symm

end Parisi.ColumnSwap.Proofs
