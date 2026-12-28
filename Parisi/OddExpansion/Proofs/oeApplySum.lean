module
public import Parisi.OddExpansion.Statements.Components

namespace Parisi.OddExpansion.Proofs

private theorem evalList_cons_eq {X : Type} (a : ℝ × X) (l : List (ℝ × X)) (g : X → ℝ) :
    Parisi.Spatial.evalList (a :: l) g = a.1 * g a.2 + Parisi.Spatial.evalList l g := by
  simp [Parisi.Spatial.evalList]

private theorem evalList_mul_left_eq {X : Type} (z : ℝ) (l : List (ℝ × X)) (g : X → ℝ) :
    z * Parisi.Spatial.evalList l g = Parisi.Spatial.evalList l (fun u => z * g u) := by
  induction l with
  | nil => simp [Parisi.Spatial.evalList]
  | cons a l ih =>
    simp only [evalList_cons_eq, mul_add, ih]
    ring

private theorem sum_mul_evalList_eq {ι X : Type} [Fintype ι] (M : ι → ℝ)
    (l : List (ℝ × X)) (f : X → ι → ℝ) :
    ∑ y, M y * Parisi.Spatial.evalList l (fun u => f u y) =
      Parisi.Spatial.evalList l (fun u => ∑ y, M y * f u y) := by
  induction l with
  | nil => simp [Parisi.Spatial.evalList]
  | cons a l ih =>
    simp only [evalList_cons_eq, mul_add, Finset.sum_add_distrib]
    rw [ih, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    ring

public theorem oeApplySum : Parisi.oeApplySumStatement := by
  intro d L N l hN σ x z
  have hN' : ∀ y, N.input.value σ y = Parisi.Spatial.evalList l (fun u => u.form.value σ y) :=
    fun y => hN σ y
  have key := sum_mul_evalList_eq (fun y => (Parisi.Spatial.matrix N.chain σ) x y) l
    (fun u y => u.form.value σ y)
  have hz := evalList_mul_left_eq z l
    (fun u => ∑ y, (Parisi.Spatial.matrix N.chain σ) x y * u.form.value σ y)
  simp only [Parisi.Spatial.applyChain, Parisi.Spatial.act, hN']
  rw [key]
  exact hz

end Parisi.OddExpansion.Proofs
