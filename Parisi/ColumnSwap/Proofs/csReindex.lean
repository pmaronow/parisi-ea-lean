module
public import Parisi.ColumnSwap.Statements.Schur

namespace Parisi.ColumnSwap.Proofs

public theorem csReindex : Parisi.csReindexStatement := by
  unfold Parisi.csReindexStatement
  intro d L M a t c ht hc hM
  unfold Parisi.ColumnSwap.sumsBound

  have eRow : ∀ z : Parisi.Torus d L, ∑ y, a (y - z) = ∑ h, a h := fun z =>
    Equiv.sum_comp (Equiv.subRight z) a

  have eCol : ∀ y : Parisi.Torus d L, ∑ z, a (y - z) = ∑ h, a h := fun y =>
    Equiv.sum_comp (Equiv.subLeft y) a
  have hrow : ∀ z, ∑ y, |M z y| ≤ c * t := by
    intro z
    calc ∑ y, |M z y| ≤ ∑ y, a (y - z) * t := Finset.sum_le_sum fun y _ => hM z y
      _ = (∑ y, a (y - z)) * t := by rw [Finset.sum_mul]
      _ = (∑ h, a h) * t := by rw [eRow z]
      _ ≤ c * t := mul_le_mul_of_nonneg_right hc ht
  have hcol : ∀ y, ∑ z, |M z y| ≤ c * t := by
    intro y
    calc ∑ z, |M z y| ≤ ∑ z, a (y - z) * t := Finset.sum_le_sum fun z _ => hM z y
      _ = (∑ z, a (y - z)) * t := by rw [Finset.sum_mul]
      _ = (∑ h, a h) * t := by rw [eCol y]
      _ ≤ c * t := mul_le_mul_of_nonneg_right hc ht
  exact ⟨hrow, hcol⟩

end Parisi.ColumnSwap.Proofs
