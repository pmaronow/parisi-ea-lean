module
public import Parisi.OddExpansion.Statements.Components

namespace Parisi.OddExpansion.Proofs

private theorem evalList_cons_aux {X : Type} (c : ℝ) (a : X) (l : List (ℝ × X))
    (g : X → ℝ) :
    Parisi.Spatial.evalList ((c, a) :: l) g = c * g a + Parisi.Spatial.evalList l g := by
  simp [Parisi.Spatial.evalList]

private theorem mean_add_aux {V : Type} [Fintype V] (a b : V → ℝ) :
    Parisi.mean (fun x => a x + b x) = Parisi.mean a + Parisi.mean b := by
  unfold Parisi.mean
  rw [Finset.sum_add_distrib, add_div]

private theorem mean_const_mul_aux {V : Type} [Fintype V] (c : ℝ) (a : V → ℝ) :
    Parisi.mean (fun x => c * a x) = c * Parisi.mean a := by
  unfold Parisi.mean
  rw [← Finset.mul_sum, mul_div_assoc]

private theorem mean_evalList_aux {X : Type} {V : Type} [Fintype V]
    (l : List (ℝ × X)) (f : X → V → ℝ) :
    Parisi.mean (fun x => Parisi.Spatial.evalList l (fun u => f u x)) =
      Parisi.Spatial.evalList l (fun u => Parisi.mean (f u)) := by
  induction l with
  | nil => simp [Parisi.Spatial.evalList, Parisi.mean]
  | cons hd l ih =>
    obtain ⟨c, a⟩ := hd
    simp only [evalList_cons_aux]
    rw [mean_add_aux, mean_const_mul_aux, ih]

public theorem oeMeanSum : Parisi.oeMeanSumStatement := by
  unfold Parisi.oeMeanSumStatement
  intro d L X l f
  exact mean_evalList_aux l f

end Parisi.OddExpansion.Proofs
