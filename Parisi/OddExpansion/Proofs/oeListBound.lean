module
public import Parisi.OddExpansion.Statements.High

namespace Parisi.OddExpansion.Proofs

private theorem oeList_abs_evalList_le (X : Type) (f : X → ℝ) (b : ℝ) :
    ∀ (l : List (ℝ × X)), (∀ u ∈ l, |f u.2| ≤ b) →
      |Parisi.Spatial.evalList l f| ≤ Parisi.Spatial.mass l * b
  | [], _ => by
    simp [Parisi.Spatial.evalList, Parisi.Spatial.mass]
  | (w, x) :: l, h => by
    have hx : |f x| ≤ b := h (w, x) (List.mem_cons_self)
    have ht : ∀ u ∈ l, |f u.2| ≤ b := fun u hu => h u (List.mem_cons_of_mem _ hu)
    have ih := oeList_abs_evalList_le X f b l ht
    have hsplit : Parisi.Spatial.evalList ((w, x) :: l) f
        = w * f x + Parisi.Spatial.evalList l f := by
      simp only [Parisi.Spatial.evalList, List.map_cons, List.sum_cons]
    have hmass : Parisi.Spatial.mass ((w, x) :: l)
        = |w| + Parisi.Spatial.mass l := by
      simp only [Parisi.Spatial.mass, List.map_cons, List.sum_cons]
    rw [hsplit, hmass]
    calc |w * f x + Parisi.Spatial.evalList l f|
        ≤ |w * f x| + |Parisi.Spatial.evalList l f| := abs_add_le _ _
      _ = |w| * |f x| + |Parisi.Spatial.evalList l f| := by rw [abs_mul]
      _ ≤ |w| * b + Parisi.Spatial.mass l * b :=
          add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg w)) ih
      _ = (|w| + Parisi.Spatial.mass l) * b := by ring

public theorem oeListBound : Parisi.oeListBoundStatement := by
  intro X l f b a hb ha hl
  calc |Parisi.Spatial.evalList l f| ≤ Parisi.Spatial.mass l * b :=
        oeList_abs_evalList_le X f b l hl
    _ ≤ a * b := mul_le_mul_of_nonneg_right ha hb

end Parisi.OddExpansion.Proofs
