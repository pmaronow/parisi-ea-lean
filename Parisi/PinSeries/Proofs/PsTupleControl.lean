module
public import Parisi.PinSeries.Statements.Finite
public import Mathlib.Algebra.Order.Chebyshev

namespace Parisi.PinSeries.Proofs

private theorem energy_tuple_sum_le {I S : Type} [Fintype I] (M : Finset I) {n : ℕ}
    (A : S → I → ℝ) (v : Fin n → S) (D : ℝ) (hD : ∀ h, Parisi.psEnergy M (A h) ≤ D) :
    Parisi.psEnergy M (fun j => ∑ r, A (v r) j) ≤ (n : ℝ) ^ 2 * D := by
  unfold Parisi.psEnergy
  calc ∑ j ∈ M, (∑ r, A (v r) j) ^ 2
      ≤ ∑ j ∈ M, (n : ℝ) * ∑ r, (A (v r) j) ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        have key := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
          (f := fun r => A (v r) j)
        simpa [Finset.card_univ, Fintype.card_fin] using key
    _ = (n : ℝ) * ∑ r, ∑ j ∈ M, (A (v r) j) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (n : ℝ) * ∑ _r : Fin n, D := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
        apply Finset.sum_le_sum
        intro r _
        exact hD (v r)
    _ = (n : ℝ) ^ 2 * D := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

public theorem PsTupleControl : Parisi.PsTupleControlStatement := by
  intro d L I J _ _ A w B M D hD0 hA n q hq v l
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmax_n : (n : ℝ) ≤ max (n : ℝ) q := le_max_left _ _
  have hmax_q : q ≤ max (n : ℝ) q := le_max_right _ _
  have hmax0 : 0 ≤ max (n : ℝ) q := le_trans hn hmax_n
  have hT1 : (1 : ℝ) ≤ max (n : ℝ) q + 1 := by linarith
  have hnT : (n : ℝ) ≤ max (n : ℝ) q + 1 := by linarith
  have habs : |q - (n : ℝ)| ≤ max (n : ℝ) q := by
    rw [abs_le]
    constructor <;> linarith
  have hsq : (n : ℝ) ^ 2 ≤ (max (n : ℝ) q + 1) ^ 2 :=
    pow_le_pow_left₀ hn hnT 2
  have hE := energy_tuple_sum_le M A (fun r => (v r, l r)) D (fun h => hA h)
  show 1 ≤ max (n : ℝ) q + 1 ∧ 0 ≤ D ∧
      |q - (n : ℝ)| + |-q| ≤ 2 * (max (n : ℝ) q + 1) ∧
      Parisi.psEnergy M (fun j => ∑ r, A (v r, l r) j) ≤ (max (n : ℝ) q + 1) ^ 2 * D ∧
      ∀ h, Parisi.psEnergy M (A h) ≤ D
  refine ⟨hT1, hD0, ?_, ?_, hA⟩
  · rw [abs_neg, abs_of_nonneg hq]
    linarith
  · have hmul : (n : ℝ) ^ 2 * D ≤ (max (n : ℝ) q + 1) ^ 2 * D :=
      mul_le_mul_of_nonneg_right hsq hD0
    exact le_trans hE hmul
