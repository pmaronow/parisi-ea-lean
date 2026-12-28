module
public import Parisi.OddIteration.Statements.Envelope

namespace Parisi.OddIteration.Proofs

private theorem oiW_six_le (x : ℝ) (hx0 : 0 ≤ x) (m : ℕ)
    (hm : (m:ℝ) ≤ Real.rpow x (1/6:ℝ)) :
    (m:ℝ)^6 ≤ x := by
  have h6 : (x ^ (1/6:ℝ))^(6:ℕ) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
    norm_num
  calc (m:ℝ)^6 ≤ (x ^ (1/6:ℝ))^(6:ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg m) hm 6
    _ = x := h6

private theorem oiW_exp_bound (m : ℕ) :
    (2:ℝ) * (8:ℝ)^(4*m) ≤ Real.exp (1 + 12 * (m:ℝ)) := by
  have he2 : (2:ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1:ℝ)
    linarith
  have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h8 : (8:ℝ) ≤ Real.exp 3 := by
    rw [he3]
    calc (8:ℝ) = 2^3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he2 3
  have hpow : (8:ℝ)^(4*m) ≤ Real.exp (12 * (m:ℝ)) := by
    calc (8:ℝ)^(4*m) ≤ (Real.exp 3)^(4*m) := pow_le_pow_left₀ (by norm_num) h8 _
      _ = Real.exp (12 * (m:ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
  rw [Real.exp_add]
  exact mul_le_mul he2 hpow (by positivity) (by positivity)

public theorem OiVWord : Parisi.oiVWordStatement := by
  unfold Parisi.oiVWordStatement
  intro d m hx hmr
  unfold Parisi.Spatial.momentRange at hmr
  obtain ⟨hm4, hmle⟩ := hmr
  have hdpos : (0:ℝ) < (d.val:ℝ) := by exact_mod_cast d.pos
  have hx0 : (0:ℝ) ≤ Real.log (d.val:ℝ) := le_trans (by norm_num) hx
  have hsix : (m:ℝ)^6 ≤ Real.log (d.val:ℝ) := oiW_six_le _ hx0 m hmle
  have hm4R : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm4
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by linarith
  have hm2 : (m:ℝ)^2 ≤ Real.log (d.val:ℝ) :=
    le_trans (pow_le_pow_right₀ hm1 (by norm_num : 2 ≤ 6)) hsix
  have hm3 : (m:ℝ)^3 ≤ Real.log (d.val:ℝ) :=
    le_trans (pow_le_pow_right₀ hm1 (by norm_num : 3 ≤ 6)) hsix
  have h104 : 104 * (m:ℝ) ≤ Real.log (d.val:ℝ) := by
    nlinarith [sq_nonneg ((m:ℝ) - 104)]
  have hlin : 1 + 12 * (m:ℝ) ≤ Real.log (d.val:ℝ) * (1/8) := by
    linarith
  have hr : Real.rpow (d.val:ℝ) (1/8:ℝ) = Real.exp (Real.log (d.val:ℝ) * (1/8)) :=
    Real.rpow_def_of_pos hdpos _
  refine ⟨hm3, ?_⟩
  rw [hr]
  calc (2:ℝ) * (8:ℝ)^(4*m) ≤ Real.exp (1 + 12 * (m:ℝ)) := oiW_exp_bound m
    _ ≤ Real.exp (Real.log (d.val:ℝ) * (1/8)) := Real.exp_le_exp.mpr hlin

end Parisi.OddIteration.Proofs
