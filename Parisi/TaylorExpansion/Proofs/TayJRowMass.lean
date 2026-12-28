module
public import Parisi.TaylorExpansion.Statements.Jets

namespace Parisi.TaylorExpansion.Proofs

open Parisi

private theorem tayJRowMass_append {X : Type} (A B : List (ℝ × X)) :
    Spatial.mass (A ++ B) = Spatial.mass A + Spatial.mass B := by
  simp [Spatial.mass, List.map_append, List.sum_append]

private theorem tayJRowMass_flatMap {X Y : Type} (f : Y → List (ℝ × X)) (l : List Y) :
    Spatial.mass (l.flatMap f) = (l.map fun y => Spatial.mass (f y)).sum := by
  induction l with
  | nil => simp [Spatial.mass]
  | cons y ys ih =>
    rw [List.flatMap_cons, tayJRowMass_append, ih, List.map_cons, List.sum_cons]

private theorem tayJRowMass_const {α X : Type} (l : List α) (c : ℝ) (h : α → X) :
    Spatial.mass (l.map fun a => (c, h a)) = (l.length : ℝ) * |c| := by
  induction l with
  | nil => simp [Spatial.mass]
  | cons a l ih =>
    have ih' : Spatial.mass (l.map fun a => (c, h a)) = (l.length : ℝ) * |c| := ih
    simp only [Spatial.mass, List.map_cons, List.sum_cons, List.length_cons] at ih' ⊢
    rw [ih']
    push_cast
    ring

private theorem tayJRowMass_row (t : ℝ) (b : ℕ) :
    Spatial.mass ((Finset.range b).toList.map fun a => (t, (a, b))) = (b : ℝ) * |t| := by
  rw [tayJRowMass_const, Finset.length_toList, Finset.card_range]

private theorem tayJRowSum_key (n : ℕ) :
    (∑ i ∈ Finset.range n, i) * 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

private theorem tayJRowChoose (n : ℕ) :
    (n + 1).choose 2 = (∑ i ∈ Finset.range n, i) + n := by
  have h := Finset.sum_range_id (n + 1)
  rw [Finset.sum_range_succ] at h
  rw [Nat.choose_two_right, ← h]

private theorem tayJRowBlock1 (t : ℝ) (ht : 0 < t) (n : ℕ) :
    Spatial.mass ((Finset.range n).toList.flatMap fun b =>
      (Finset.range b).toList.map fun a => (t, (a, b))) =
      ((∑ i ∈ Finset.range n, i : ℕ) : ℝ) * t := by
  rw [tayJRowMass_flatMap, Finset.sum_map_toList]
  simp only [tayJRowMass_row]
  rw [← Finset.sum_mul, ← Nat.cast_sum, abs_of_pos ht]

private theorem tayJRowBlock2 (t : ℝ) (ht : 0 < t) (n : ℕ) :
    Spatial.mass ((Finset.range n).toList.map fun a => (-t * (n : ℝ), (a, n))) =
      (n : ℝ) * (t * n) := by
  rw [tayJRowMass_const, Finset.length_toList, Finset.card_range, abs_mul, abs_neg,
    abs_of_pos ht, Nat.abs_cast]

private theorem tayJRowBlock3 (t : ℝ) (ht : 0 < t) (n : ℕ) :
    Spatial.mass [(t * (((n + 1).choose 2 : ℕ) : ℝ), (n, n + 1))] =
      t * (((n + 1).choose 2 : ℕ) : ℝ) := by
  simp only [Spatial.mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [abs_of_nonneg (mul_nonneg ht.le (Nat.cast_nonneg _))]

public theorem TayJRowMass : Parisi.TayJRowMassStatement := by
  intro t ht n _hn
  unfold tayJRows
  rw [tayJRowMass_append, tayJRowMass_append, tayJRowBlock1 t ht n,
    tayJRowBlock2 t ht n, tayJRowBlock3 t ht n, tayJRowChoose n]
  have hk : ((∑ i ∈ Finset.range n, i : ℕ) : ℝ) * 2 + (n : ℝ) = (n : ℝ) * n := by
    exact_mod_cast tayJRowSum_key n
  push_cast at hk ⊢
  linear_combination t * hk

end Parisi.TaylorExpansion.Proofs
