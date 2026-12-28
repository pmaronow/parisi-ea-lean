module
public import Parisi.Factor.Statements.Width

namespace Parisi.Factor.Proofs

open MeasureTheory

private theorem faRows_sum_prod_bound {J V : Type} [Fintype J] [Fintype V] (b : V → ℝ) :
    ∑ r : J × V, b r.2 = (Fintype.card J : ℝ) * ∑ i, b i := by
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

public theorem faIntegrateRows : Parisi.faIntegrateRowsStatement := by
  intro V J Ω _ _ _ P X b A B hA hB hX
  have hint : ∀ r, Integrable (X r) P.toMeasure := fun r => (hX r).1
  have hsum : Integrable (fun g => ∑ r, X r g) P.toMeasure :=
    integrable_finsetSum _ (fun r _ => hint r)
  refine ⟨hsum.const_mul A, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun r _ => hint r)]
  have h1 : ∑ r, ∫ g, X r g ∂P.toMeasure ≤ ∑ r : J × V, b r.2 :=
    Finset.sum_le_sum (fun r _ => (hX r).2)
  have h2 : ∑ r : J × V, b r.2 = (Fintype.card J : ℝ) * ∑ i, b i :=
    faRows_sum_prod_bound b
  have hcard : (0 : ℝ) ≤ (Fintype.card J : ℝ) := Nat.cast_nonneg _
  have h3 : (Fintype.card J : ℝ) * ∑ i, b i ≤ (Fintype.card J : ℝ) * B :=
    mul_le_mul_of_nonneg_left hB hcard
  calc A * ∑ r, ∫ g, X r g ∂P.toMeasure
      ≤ A * ((Fintype.card J : ℝ) * ∑ i, b i) :=
        mul_le_mul_of_nonneg_left (h1.trans_eq h2) hA
    _ ≤ A * ((Fintype.card J : ℝ) * B) := mul_le_mul_of_nonneg_left h3 hA
    _ = (A * (Fintype.card J : ℝ)) * B := by ring

end Parisi.Factor.Proofs
