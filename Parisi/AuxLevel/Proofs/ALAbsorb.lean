module
public import Parisi.AuxLevel.Statements.Scale

namespace Parisi.AuxLevel.Proofs

open Parisi

private lemma absorb_core (b r h : ℝ) (hb : 20 ≤ b)
    (hr : (Real.exp (-(b^5)))⁻¹ ≤ r) (hh : h ≤ 8 * Real.exp (2 * b^5 - b^6 / 4)) :
    3 / r + 5 * h ≤ Real.exp (-(b^5) / 2) := by
  have hb0 : 0 ≤ b := by linarith
  have hX : 0 ≤ b^5 := pow_nonneg hb0 5
  have hX100 : (100:ℝ) ≤ b^5 := by
    have h1 : (20:ℝ)^5 ≤ b^5 := pow_le_pow_left₀ (by norm_num) hb 5
    norm_num at h1
    linarith
  have hb6 : 20 * b^5 ≤ b^6 := by
    have e : b^6 = b^5 * b := by ring
    rw [e]
    nlinarith
  have hsplit : -(b^5) / 2 = -(b^5 / 2) := by ring
  rw [hsplit]
  have hu0 : 0 < Real.exp (-(b^5 / 2)) := Real.exp_pos _
  have hE : Real.exp (b^5 / 2) * Real.exp (-(b^5 / 2)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hEge : b^5 / 2 + 1 ≤ Real.exp (b^5 / 2) := Real.add_one_le_exp _
  have hE51 : (51:ℝ) ≤ Real.exp (b^5 / 2) := by linarith
  have hu51 : 51 * Real.exp (-(b^5 / 2)) ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hE51) hu0.le]
  have hexp1 : Real.exp (-(b^5)) = Real.exp (-(b^5 / 2)) * Real.exp (-(b^5 / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp2 : Real.exp (2 * b^5 - b^6 / 4) ≤ Real.exp (-(b^5)) := by
    apply Real.exp_le_exp.2
    linarith
  have hp0 : 0 < Real.exp (-(b^5)) := Real.exp_pos _
  have hr0 : 0 < r := lt_of_lt_of_le (inv_pos.2 hp0) hr
  have hpr : 1 ≤ Real.exp (-(b^5)) * r := by
    have h1 := mul_le_mul_of_nonneg_left hr hp0.le
    rwa [mul_inv_cancel₀ hp0.ne'] at h1
  have h3 : 3 / r ≤ 3 * Real.exp (-(b^5)) := by
    rw [div_le_iff₀ hr0]
    nlinarith
  have h5 : 5 * h ≤ 40 * Real.exp (-(b^5)) := by
    linarith
  have hfin : 43 * (Real.exp (-(b^5 / 2)) * Real.exp (-(b^5 / 2)))
      ≤ Real.exp (-(b^5 / 2)) := by
    nlinarith [mul_le_mul_of_nonneg_left hu51 hu0.le,
      mul_nonneg hu0.le hu0.le]
  linarith [h3, h5, hexp1, hfin]

public theorem ALAbsorb : Parisi.ALAbsorbStatement := by
  unfold Parisi.ALAbsorbStatement
  intro b r h hb hr hh
  exact absorb_core b r h hb hr hh

end Parisi.AuxLevel.Proofs
