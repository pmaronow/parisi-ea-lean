module
public import Parisi.Factor.Statements.Estimate

namespace Parisi.Factor.Proofs

private theorem sum_norm_le_sum_abs_parts (V : Type) [Fintype V] (z : V → ℂ) :
    (∑ i, ‖z i‖) ≤ (∑ i, |(z i).re|) + ∑ i, |(z i).im| := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Complex.norm_le_abs_re_add_abs_im (z i)

private theorem sum_norm_le_two_mul (V : Type) [Fintype V] (z : V → ℂ) (A r : ℝ)
    (hre : (∑ i, |(z i).re|) ≤ A * (Fintype.card V * r))
    (him : (∑ i, |(z i).im|) ≤ A * (Fintype.card V * r)) :
    (∑ i, ‖z i‖) ≤ 2 * A * r * (Fintype.card V : ℝ) := by
  calc (∑ i, ‖z i‖) ≤ (∑ i, |(z i).re|) + ∑ i, |(z i).im| :=
        sum_norm_le_sum_abs_parts V z
    _ ≤ A * (Fintype.card V * r) + A * (Fintype.card V * r) := add_le_add hre him
    _ = 2 * A * r * (Fintype.card V : ℝ) := by ring

public theorem faNormalize : Parisi.faNormalizeStatement := by
  intro V _ _ z A r hr hre him
  unfold Parisi.mean
  have hN : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hN]
  have h2 := sum_norm_le_two_mul V z A r hre him
  have hslack : 0 ≤ r * (Fintype.card V : ℝ) := mul_nonneg hr hN.le
  have hreg : (1 + 2 * A) * r * (Fintype.card V : ℝ) =
      2 * A * r * (Fintype.card V : ℝ) + r * (Fintype.card V : ℝ) := by ring
  linarith [hreg, h2, hslack]

end Parisi.Factor.Proofs
