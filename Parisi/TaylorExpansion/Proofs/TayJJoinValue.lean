module
public import Parisi.TaylorExpansion.Statements.Jets

namespace Parisi.TaylorExpansion.Proofs

private lemma evalList_flatMap_aux {X Y : Type} (l : List Y) (f : Y → List (ℝ × X))
    (g : X → ℝ) :
    Spatial.evalList (l.flatMap f) g =
      (l.map fun b => Spatial.evalList (f b) g).sum := by
  induction l with
  | nil => simp [Spatial.evalList]
  | cons b l ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
    unfold Spatial.evalList
    simp [List.map_append, List.sum_append]

private lemma evalList_map_div_aux {X : Type} (V : List (ℝ × X)) (c : ℝ) (g : X → ℝ) :
    Spatial.evalList (V.map fun a => (a.1 / c, a.2)) g = Spatial.evalList V g / c := by
  unfold Spatial.evalList
  induction V with
  | nil => simp
  | cons a V ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    simp only [List.map_map, Function.comp_def] at ih ⊢
    rw [add_div, ← ih]
    ring

public theorem TayJJoinValue : Parisi.TayJJoinValueStatement := by
  unfold Parisi.TayJJoinValueStatement
  intro m V d L x s σ
  simp only [Parisi.tayPoly, Parisi.tayJJoin]
  rw [evalList_flatMap_aux, ← Finset.sum_map_toList]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l _
  exact evalList_map_div_aux _ _ _

end Parisi.TaylorExpansion.Proofs
