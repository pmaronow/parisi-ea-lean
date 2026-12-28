module
public import Parisi.AuxLevel.Statements.Scale

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private theorem kappa_bounds_aux (d : Dim) (h : (20 : ℝ) ≤ Real.log d.val) :
    0 < kappa d ∧ kappa d < 1 := by
  have hx : 0 < Real.log d.val := by linarith
  have hx5 : 0 < (Real.log d.val) ^ 5 := pow_pos hx 5
  constructor
  · exact Real.exp_pos _
  · show Real.exp (-(Real.log d.val) ^ 5) < 1
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)

public theorem ALCeiling : Parisi.ALCeilingStatement := by
  intro d h hlev
  obtain ⟨hκ, hκ1⟩ := kappa_bounds_aux d h

  have hK : 1 < (kappa d)⁻¹ := by
    rw [one_lt_inv_iff₀]
    exact ⟨hκ, hκ1⟩
  have hKnn : 0 ≤ (kappa d)⁻¹ := by linarith
  have hκK : kappa d * (kappa d)⁻¹ = 1 := mul_inv_cancel₀ hκ.ne'
  have hceilge : (kappa d)⁻¹ ≤ (⌈(kappa d)⁻¹⌉₊ : ℝ) := Nat.le_ceil _
  have hceillt : (⌈(kappa d)⁻¹⌉₊ : ℝ) < (kappa d)⁻¹ + 1 := Nat.ceil_lt_add_one hKnn

  have hLeq : (levels d : ℝ) = (⌈(kappa d)⁻¹⌉₊ : ℝ) := by rw [hlev]
  have hdep : depth d + 1 = levels d := rfl
  have hLgt1 : (1 : ℝ) < (levels d : ℝ) := by linarith
  have hLnat1 : 1 < levels d := by exact_mod_cast hLgt1
  have hLnat2 : 2 ≤ levels d := by omega
  have hL2 : (2 : ℝ) ≤ (levels d : ℝ) := by exact_mod_cast hLnat2
  have hLupper : (levels d : ℝ) ≤ 2 * (kappa d)⁻¹ := by linarith
  refine ⟨?_, ?_, hLupper, ?_⟩
  · omega
  · linarith
  · have hδ : delta d = kappa d / (levels d : ℝ) := rfl
    rw [hδ, le_div_iff₀ (by linarith : (0 : ℝ) < (levels d : ℝ))]
    have hkL : kappa d * (levels d : ℝ) ≤ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hLupper hκ.le]
    nlinarith [mul_le_mul_of_nonneg_left hkL hκ.le]

end Parisi.AuxLevel.Proofs
