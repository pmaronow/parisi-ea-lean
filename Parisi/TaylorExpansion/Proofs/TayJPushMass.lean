module
public import Parisi.TaylorExpansion.Statements.Jets

namespace Parisi.TaylorExpansion.Proofs

open Parisi

private theorem mass_append_pairs {X : Type} (l₁ l₂ : List (ℝ × X)) :
    Spatial.mass (l₁ ++ l₂) = Spatial.mass l₁ + Spatial.mass l₂ := by
  simp [Spatial.mass]

private theorem mass_map_push (c : ℝ) (x : ℕ × ℕ) (V : TayWords) :
    Spatial.mass (V.map fun v => (c * v.1, x :: v.2)) = |c| * Spatial.mass V := by
  unfold Spatial.mass
  induction V with
  | nil => simp
  | cons v V ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [abs_mul, ih]
    ring

private theorem mass_cons_row {X : Type} (a : ℝ × X) (A : List (ℝ × X)) :
    Spatial.mass (a :: A) = |a.1| + Spatial.mass A := by
  simp [Spatial.mass]

private theorem mass_tayJPush (A : TayJRows) (V : TayWords) :
    Spatial.mass (tayJPush A V) = Spatial.mass A * Spatial.mass V := by
  induction A with
  | nil => simp [tayJPush, Spatial.mass]
  | cons a A ih =>
    have h : tayJPush (a :: A) V =
        (V.map fun v => (a.1 * v.1, a.2 :: v.2)) ++ tayJPush A V := by
      simp [tayJPush]
    rw [h, mass_append_pairs, mass_map_push, ih, mass_cons_row]
    ring

public theorem TayJPushMass : Parisi.TayJPushMassStatement := by
  unfold Parisi.TayJPushMassStatement
  intro A V
  exact mass_tayJPush A V

end Parisi.TaylorExpansion.Proofs
