module
public import Parisi.TaylorExpansion.Statements.Absorption

namespace Parisi.TaylorExpansion.Proofs

private theorem tayLogRegime_core (C A x t : ℝ) (hC : 1 ≤ C) (hA : 1 ≤ A)
    (hx : 0 < x) (h : x ^ 20 ≤ A * t) :
    A * (1 + 8 * C) * x ^ 19 ≤ t * (A ^ 2 * (1 + 8 * C) / x) := by
  have hA0 : 0 ≤ A := by linarith
  have hK : 0 ≤ A * (1 + 8 * C) := mul_nonneg hA0 (by linarith)
  have h1 : A * (1 + 8 * C) * x ^ 20 ≤ A * (1 + 8 * C) * (A * t) :=
    mul_le_mul_of_nonneg_left h hK
  have key : A * (1 + 8 * C) * x ^ 19 ≤ A * (1 + 8 * C) * (A * t) / x := by
    rw [le_div_iff₀ hx]
    calc A * (1 + 8 * C) * x ^ 19 * x = A * (1 + 8 * C) * x ^ 20 := by ring
      _ ≤ A * (1 + 8 * C) * (A * t) := h1
  calc A * (1 + 8 * C) * x ^ 19 ≤ A * (1 + 8 * C) * (A * t) / x := key
    _ = t * (A ^ 2 * (1 + 8 * C) / x) := by ring

public theorem TayLogRegime : Parisi.TayLogRegimeStatement := by
  intro C A x t hC hA hx h
  exact tayLogRegime_core C A x t hC hA hx h

end Parisi.TaylorExpansion.Proofs
