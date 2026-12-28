module
public import Parisi.ColumnSwap.Statements.Exchange

namespace Parisi.ColumnSwap.Proofs

public theorem csLinear : Parisi.csLinearStatement := by
  unfold Parisi.csLinearStatement
  intro p i d L n h B A C G H X hA hC hG hH hX hpt

  have mean_sub : ∀ a b : Parisi.Torus d L → ℝ,
      Parisi.mean (fun x => a x - b x) = Parisi.mean a - Parisi.mean b := by
    intro a b
    unfold Parisi.mean
    rw [Finset.sum_sub_distrib, sub_div]
  have mean_add : ∀ a b : Parisi.Torus d L → ℝ,
      Parisi.mean (fun x => a x + b x) = Parisi.mean a + Parisi.mean b := by
    intro a b
    unfold Parisi.mean
    rw [Finset.sum_add_distrib, add_div]
  have mean_mul : ∀ (c : ℝ) (a : Parisi.Torus d L → ℝ),
      Parisi.mean (fun x => c * a x) = c * Parisi.mean a := by
    intro c a
    unfold Parisi.mean
    rw [← Finset.mul_sum, mul_div_assoc]

  have rep : ∀ (B' : Finset (Parisi.Torus d L)) (f : Parisi.Spatial.Test d L),
      Parisi.Spatial.First n f →
      Parisi.Spatial.expect p i B' f = ∑ a : Parisi.ColumnSwap.Slots d L n,
        Parisi.ColumnSwap.table p i B' a * f (Parisi.ColumnSwap.pad a) :=
    fun B' f hf => (h B').2.2 f hf

  have row : ∀ x : Parisi.Torus d L,
      2 * Parisi.Spatial.expect p i (Parisi.Spatial.shiftPins x B) (fun σ => A σ x)
        - ∑ y, Parisi.Spatial.expect p i (Parisi.Spatial.shiftPins x B) (fun σ => X y σ x)
        - Parisi.Spatial.expect p i (Parisi.Spatial.shiftPins x B) (fun σ => C σ x)
      = Parisi.Spatial.expect p i (Parisi.Spatial.shiftPins x B) (fun σ => G σ x)
        + Parisi.Spatial.expect p i (Parisi.Spatial.shiftPins x B) (fun σ => H σ x) := by
    intro x
    have hX' : ∑ y, Parisi.Spatial.expect p i (Parisi.Spatial.shiftPins x B) (fun σ => X y σ x)
        = ∑ a : Parisi.ColumnSwap.Slots d L n,
          Parisi.ColumnSwap.table p i (Parisi.Spatial.shiftPins x B) a
            * ∑ y, X y (Parisi.ColumnSwap.pad a) x := by
      rw [Finset.sum_congr rfl (fun y _ => rep (Parisi.Spatial.shiftPins x B) _ (hX y x)),
        Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
    rw [hX', rep (Parisi.Spatial.shiftPins x B) _ (hA x), rep (Parisi.Spatial.shiftPins x B) _ (hC x),
      rep (Parisi.Spatial.shiftPins x B) _ (hG x), rep (Parisi.Spatial.shiftPins x B) _ (hH x)]
    have hsum : ∑ a : Parisi.ColumnSwap.Slots d L n,
        Parisi.ColumnSwap.table p i (Parisi.Spatial.shiftPins x B) a
          * (2 * A (Parisi.ColumnSwap.pad a) x - ∑ y, X y (Parisi.ColumnSwap.pad a) x
            - C (Parisi.ColumnSwap.pad a) x)
        = ∑ a : Parisi.ColumnSwap.Slots d L n,
          Parisi.ColumnSwap.table p i (Parisi.Spatial.shiftPins x B) a
            * (G (Parisi.ColumnSwap.pad a) x + H (Parisi.ColumnSwap.pad a) x) :=
      Finset.sum_congr rfl (fun a _ => by rw [hpt (Parisi.ColumnSwap.pad a) x])
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
    have h2 : ∑ a : Parisi.ColumnSwap.Slots d L n,
        Parisi.ColumnSwap.table p i (Parisi.Spatial.shiftPins x B) a * (2 * A (Parisi.ColumnSwap.pad a) x)
        = 2 * ∑ a : Parisi.ColumnSwap.Slots d L n,
          Parisi.ColumnSwap.table p i (Parisi.Spatial.shiftPins x B) a * A (Parisi.ColumnSwap.pad a) x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _ => by ring)
    linarith [hsum, h2]
  unfold Parisi.ColumnSwap.avg
  have key := congrArg Parisi.mean (funext row)
  rw [mean_sub, mean_sub, mean_mul, mean_add] at key
  linarith [key]

end Parisi.ColumnSwap.Proofs
