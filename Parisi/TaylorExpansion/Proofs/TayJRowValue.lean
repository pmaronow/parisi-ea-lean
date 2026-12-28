module
public import Parisi.TaylorExpansion.Statements.Jets

namespace Parisi.TaylorExpansion.Proofs

open Parisi Parisi.Spatial

private lemma evalList_append_row {X : Type} (l₁ l₂ : List (ℝ × X)) (f : X → ℝ) :
    evalList (l₁ ++ l₂) f = evalList l₁ f + evalList l₂ f := by
  unfold evalList
  rw [List.map_append, List.sum_append]

private lemma evalList_singleton_row {X : Type} (w : ℝ) (x : X) (f : X → ℝ) :
    evalList [(w, x)] f = w * f x := by
  simp [evalList]

private lemma evalList_flatMap_row {X Y : Type} (l : List Y) (g : Y → List (ℝ × X))
    (f : X → ℝ) :
    evalList (l.flatMap g) f = (l.map fun y => evalList (g y) f).sum := by
  induction l with
  | nil => simp [evalList]
  | cons y l ih =>
    rw [List.flatMap_cons, evalList_append_row, ih, List.map_cons, List.sum_cons]

private lemma evalList_row (t : ℝ) (b : ℕ) (f : ℕ × ℕ → ℝ) :
    evalList ((Finset.range b).toList.map fun a => (t, a, b)) f =
      ∑ a ∈ Finset.range b, t * f (a, b) := by
  simp only [evalList, List.map_map, Function.comp_def, Finset.sum_map_toList]

public theorem TayJRowValue : Parisi.TayJRowValueStatement := by
  unfold Parisi.TayJRowValueStatement
  intro t n d L x s σ
  unfold Parisi.tayJRows
  rw [evalList_append_row, evalList_append_row, evalList_singleton_row,
    evalList_flatMap_row]
  simp only [evalList_row, Finset.sum_map_toList]
  have hA : ∑ y ∈ Finset.range n, ∑ a ∈ Finset.range y, t * pairScore x s σ a y =
      t * ∑ y ∈ Finset.range n, ∑ a ∈ Finset.range y, pairScore x s σ a y := by
    simp only [Finset.mul_sum]
  have hB : ∑ a ∈ Finset.range n, (-t * n) * pairScore x s σ a n =
      (-t * n) * ∑ a ∈ Finset.range n, pairScore x s σ a n := by
    simp only [Finset.mul_sum]
  simp only [Parisi.Spatial.score]
  rw [hA, hB]
  ring

end Parisi.TaylorExpansion.Proofs
