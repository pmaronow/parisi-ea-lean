module
public import Parisi.PinSeries.Statements.Growth

namespace Parisi.PinSeries.Proofs

private lemma psG_core (U P J H X M : ℝ) (hH : 0 ≤ H) (hX : 1 ≤ X)
    (hM : U ≤ M) (hPJH : P + J + H ≤ M) :
    Real.exp (U * X) ≤ Real.exp (M * X) ∧
      Real.exp (P * X + J * X) * H ≤ Real.exp (M * X) := by
  have hX0 : 0 ≤ X := by linarith
  have hHX : H ≤ H * X := le_mul_of_one_le_right hH hX
  have hHXexp : H * X ≤ Real.exp (H * X) := by
    linarith [Real.add_one_le_exp (H * X)]
  have hH_exp : H ≤ Real.exp (H * X) := le_trans hHX hHXexp
  refine ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hM hX0), ?_⟩
  calc Real.exp (P * X + J * X) * H
      ≤ Real.exp (P * X + J * X) * Real.exp (H * X) :=
        mul_le_mul_of_nonneg_left hH_exp (Real.exp_pos _).le
    _ = Real.exp ((P + J + H) * X) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp (M * X) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hPJH hX0)

public theorem PsGConstants : Parisi.PsGConstantsStatement := by
  unfold Parisi.PsGConstantsStatement
  intro U P J
  have hH : 0 ≤ ∑' k : ℕ, 1 / (1 + (k:ℝ))^2 :=
    tsum_nonneg fun k => by positivity
  refine ⟨1 + |U| + |P| + |J| + ∑' k : ℕ, 1 / (1 + (k:ℝ))^2,
    by linarith [abs_nonneg U, abs_nonneg P, abs_nonneg J], ?_⟩
  intro m hm
  have hm4 : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hX : (1:ℝ) ≤ (m:ℝ)^19 := one_le_pow₀ (by linarith)
  have hU : U ≤ 1 + |U| + |P| + |J| + ∑' k : ℕ, 1 / (1 + (k:ℝ))^2 := by
    linarith [le_abs_self U, abs_nonneg P, abs_nonneg J]
  have hPJH : P + J + (∑' k : ℕ, 1 / (1 + (k:ℝ))^2)
      ≤ 1 + |U| + |P| + |J| + ∑' k : ℕ, 1 / (1 + (k:ℝ))^2 := by
    linarith [le_abs_self P, le_abs_self J, abs_nonneg U]
  exact psG_core U P J _ _ _ hH hX hU hPJH

end Parisi.PinSeries.Proofs
