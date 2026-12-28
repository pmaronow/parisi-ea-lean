module
public import Parisi.Permutations.Statements.Trace

namespace Parisi.Permutations.Proofs

open Parisi.Local

private theorem permRowCost_pointwise {x d c : ℝ} (hd0 : 0 ≤ d) (hdc : d ≤ c) :
    x * d ≤ d + c * |x - 1| := by
  have h1 : (x - 1) * d ≤ |x - 1| * d :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hd0
  have h2 : |x - 1| * d ≤ |x - 1| * c :=
    mul_le_mul_of_nonneg_left hdc (abs_nonneg _)
  have h3 : x * d = d + (x - 1) * d := by ring
  have h4 : c * |x - 1| = |x - 1| * c := mul_comm _ _
  linarith

public theorem PermRowCost : Parisi.PermRowCostStatement := by
  intro V _ _ K C d hd hmean
  have hC0 : (0 : ℝ) ≤ C.val := le_trans zero_le_one C.property
  have hpt : ∀ i, row K i * d i ≤ d i + C.val * |row K i - 1| :=
    fun i => permRowCost_pointwise (hd i).1 (hd i).2
  have hsum : ∑ i, row K i * d i ≤ ∑ i, (d i + C.val * |row K i - 1|) :=
    Finset.sum_le_sum fun i _ => hpt i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hN : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos
  unfold Parisi.mean at hmean ⊢
  calc (∑ i, row K i * d i) / (Fintype.card V : ℝ)
      ≤ (∑ i, d i + C.val * ∑ i, |row K i - 1|) / (Fintype.card V : ℝ) :=
        div_le_div_of_nonneg_right hsum hN.le
    _ = (∑ i, d i) / (Fintype.card V : ℝ) +
          C.val * ((∑ i, |row K i - 1|) / (Fintype.card V : ℝ)) := by
        rw [add_div, mul_div_assoc]
    _ ≤ (∑ i, d i) / (Fintype.card V : ℝ) + C.val * Real.sqrt (defect K) :=
        by
          have hm := mul_le_mul_of_nonneg_left hmean hC0
          linarith

end Parisi.Permutations.Proofs
