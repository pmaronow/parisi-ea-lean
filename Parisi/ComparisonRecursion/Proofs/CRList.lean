module
public import Parisi.ComparisonRecursion.Statements.Positive

namespace Parisi.ComparisonRecursion.Proofs

private theorem abs_evalList_le_mass_mul {X : Type} (Y : ℝ) (hY : 0 ≤ Y) :
    ∀ (l : List (ℝ × X)) (f : X → ℝ), (∀ a ∈ l, |f a.2| ≤ Y) →
      |Parisi.Spatial.evalList l f| ≤ Parisi.Spatial.mass l * Y
  | [], f, _ => by
    simp [Parisi.Spatial.evalList, Parisi.Spatial.mass]
  | a :: l, f, h => by
    have hEval : Parisi.Spatial.evalList (a :: l) f = a.1 * f a.2 + Parisi.Spatial.evalList l f := by
      simp [Parisi.Spatial.evalList]
    have hMass : Parisi.Spatial.mass (a :: l) = |a.1| + Parisi.Spatial.mass l := by
      simp [Parisi.Spatial.mass]
    have hhead : |a.1 * f a.2| ≤ |a.1| * Y := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h a (List.mem_cons_self)) (abs_nonneg _)
    have htail : |Parisi.Spatial.evalList l f| ≤ Parisi.Spatial.mass l * Y :=
      abs_evalList_le_mass_mul Y hY l f (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [hEval, hMass, add_mul]
    have htri := abs_add_le (a.1 * f a.2) (Parisi.Spatial.evalList l f)
    linarith

public theorem CRList : Parisi.CRListStatement := by
  intro X l f U Y hY hU hf
  have hmain := abs_evalList_le_mass_mul Y hY l f hf
  exact le_trans hmain (mul_le_mul_of_nonneg_right hU hY)

end Parisi.ComparisonRecursion.Proofs
