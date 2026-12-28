module
public import Parisi.PinProducts.Statements.Orders

open scoped Classical

namespace Parisi.PinProducts.Proofs

public theorem PPCount : Parisi.PPCountStatement := by
  unfold Parisi.PPCountStatement
  intro d L B k S h
  obtain ⟨u, hu, himg⟩ := h
  unfold Parisi.PP.sumRule
  intro f a hf
  rw [Finset.sum_congr rfl hf, ← Finset.sum_filter, Finset.sum_const, himg,
    Finset.card_image_of_injective _ hu, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  ring

end Parisi.PinProducts.Proofs
