module
public import Parisi.TaylorExpansion.Statements.Jets

namespace Parisi.TaylorExpansion.Proofs

open Parisi Spatial

variable {d : Dim} {L : Side}

private theorem tayPoly_prepend (c : ℝ) (b : ℕ × ℕ) (V : TayWords)
    (x s : Torus d L) (σ : Config d L) :
    tayPoly (V.map fun v => (c * v.1, b :: v.2)) x s σ =
      c * pairScore x s σ b.1 b.2 * tayPoly V x s σ := by
  induction V with
  | nil => simp [tayPoly, evalList]
  | cons v V ih =>
    simp only [tayPoly, evalList, List.map_cons, List.sum_cons, tayWord, List.prod_cons] at ih ⊢
    linear_combination ih

private theorem tayJPush_cons_split (a : ℝ × (ℕ × ℕ)) (A : TayJRows) (V : TayWords) :
    tayJPush (a :: A) V = (V.map fun v => (a.1 * v.1, a.2 :: v.2)) ++ tayJPush A V := by
  simp only [tayJPush, List.flatMap_cons]

private theorem evalList_cons_row (x s : Torus d L) (σ : Config d L)
    (a : ℝ × (ℕ × ℕ)) (A : TayJRows) :
    evalList (a :: A) (fun p => pairScore x s σ p.1 p.2) =
      a.1 * pairScore x s σ a.2.1 a.2.2 +
        evalList A (fun p => pairScore x s σ p.1 p.2) := by
  simp [evalList]

public theorem TayJPushValue : Parisi.TayJPushValueStatement := by
  unfold Parisi.TayJPushValueStatement
  intro A V d L x s σ
  induction A with
  | nil => simp [tayJPush, tayPoly, evalList]
  | cons a A ih =>
    have hcons : tayPoly (tayJPush (a :: A) V) x s σ =
        tayPoly (V.map fun v => (a.1 * v.1, a.2 :: v.2)) x s σ +
          tayPoly (tayJPush A V) x s σ := by
      rw [tayJPush_cons_split]
      simp only [tayPoly, evalList, List.map_append, List.sum_append]
    rw [hcons, tayPoly_prepend, ih, evalList_cons_row]
    ring

end Parisi.TaylorExpansion.Proofs
