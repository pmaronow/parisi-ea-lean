module
public import Parisi.TaylorExpansion.Statements.Jets

namespace Parisi.TaylorExpansion.Proofs

private theorem absSum_flatMap_aux {X : Type} (s : List ℕ) (f : ℕ → List (ℝ × X)) :
    ((s.flatMap f).map fun a => |a.1|).sum =
      (s.map fun l => ((f l).map fun a => |a.1|).sum).sum := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]

private theorem absSum_div_aux {X : Type} (c : ℝ) (hc : 0 < c) (V : List (ℝ × X)) :
    ((V.map fun a => (a.1 / c, a.2)).map fun a => |a.1|).sum =
      (V.map fun a => |a.1|).sum / c := by
  induction V with
  | nil => simp
  | cons a V ih =>
    simp only [List.map_cons, List.sum_cons, ih, abs_div, abs_of_pos hc, add_div]

public theorem TayJJoinMass : Parisi.TayJJoinMassStatement := by
  intro m V
  simp only [Parisi.tayJJoin, Parisi.Spatial.mass]
  rw [absSum_flatMap_aux, Finset.sum_map_toList]
  apply Finset.sum_congr rfl
  intro l _
  rw [absSum_div_aux _ (by exact_mod_cast Nat.factorial_pos (l+1))]

end Parisi.TaylorExpansion.Proofs
