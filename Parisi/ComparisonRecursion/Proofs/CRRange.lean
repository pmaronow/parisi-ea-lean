module
public import Parisi.ComparisonRecursion.Statements.Scale

namespace Parisi.ComparisonRecursion.Proofs

private theorem cr_four_le_real (m : ℕ) (hm : 4 ≤ m) : (4:ℝ) ≤ (m:ℝ) := by
  exact_mod_cast hm

private theorem cr_two_mul_le (m : ℕ) (hm : 4 ≤ m) : 2 * (m:ℝ) ≤ (m:ℝ)^6 := by
  have hm4 : (4:ℝ) ≤ (m:ℝ) := cr_four_le_real m hm
  have h5 : (4:ℝ)^5 ≤ (m:ℝ)^5 := pow_le_pow_left₀ (by norm_num) hm4 5
  have e : (m:ℝ)^6 = (m:ℝ)^5 * (m:ℝ) := by ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right h5 (by linarith : (0:ℝ) ≤ (m:ℝ))]

private theorem cr_m_le_rpow (m : ℕ) (L : ℝ) (hL : (m:ℝ)^6 ≤ L) :
    (m:ℝ) ≤ Real.rpow L (1/6:ℝ) := by
  have hm0 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
  have h1 : ((m:ℝ)^6) ^ (1/6:ℝ) ≤ L ^ (1/6:ℝ) :=
    Real.rpow_le_rpow (by positivity) hL (by norm_num)
  have h2 : ((m:ℝ)^6) ^ (1/6:ℝ) = (m:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0]
    norm_num
  rw [h2] at h1
  exact h1

private theorem cr_five_mul_le (m : ℕ) (hm : 4 ≤ m) (L K : ℝ)
    (hL : (m:ℝ)^6 ≤ L) (hK0 : 0 ≤ K) :
    (m:ℝ)^5 * K ≤ L * (K / (m:ℝ)) := by
  have hm4 : (4:ℝ) ≤ (m:ℝ) := cr_four_le_real m hm
  have hm0 : (0:ℝ) < (m:ℝ) := by linarith
  have e1 : L * (K / (m:ℝ)) = (L * K) / (m:ℝ) := by ring
  rw [e1, le_div_iff₀ hm0]
  have h := mul_le_mul_of_nonneg_right hL hK0
  have e2 : (m:ℝ)^5 * K * (m:ℝ) = (m:ℝ)^6 * K := by ring
  rw [e2]
  exact h

public theorem CRRange : Parisi.CRRangeStatement := by
  intro d m K hm hL hK
  unfold Parisi.Spatial.momentRange Parisi.Spatial.smallError Parisi.Spatial.budget
  have hm4 : (4:ℝ) ≤ (m:ℝ) := cr_four_le_real m hm
  have hK0 : (0:ℝ) ≤ K := by linarith
  have hD : (0:ℝ) < ((d.val : ℕ) : ℝ) := Nat.cast_pos.mpr d.pos
  have h2m : 2 * (m:ℝ) ≤ (m:ℝ)^6 := cr_two_mul_le m hm
  have hL2 : 2 * (m:ℝ) ≤ Real.log ((d.val : ℕ) : ℝ) := le_trans h2m hL
  have hL0 : 0 ≤ Real.log ((d.val : ℕ) : ℝ) := by linarith
  have hbud : Real.rpow ((d.val : ℕ) : ℝ) (K / (m:ℝ)) =
      Real.exp (Real.log ((d.val : ℕ) : ℝ) * (K / (m:ℝ))) :=
    Real.rpow_def_of_pos hD _
  have hsm : Real.rpow ((d.val : ℕ) : ℝ) (-(m:ℝ)) =
      Real.exp (Real.log ((d.val : ℕ) : ℝ) * (-(m:ℝ))) :=
    Real.rpow_def_of_pos hD _
  rw [hbud, hsm]
  have hX := cr_five_mul_le m hm (Real.log ((d.val : ℕ) : ℝ)) K hL hK0
  have h1024 : (4:ℝ)^5 ≤ (m:ℝ)^5 := pow_le_pow_left₀ (by norm_num) hm4 5
  have hm5' : (m:ℝ)^5 ≤ (m:ℝ)^5 * K := le_mul_of_one_le_right (by positivity) hK
  have hK5 : K ≤ (m:ℝ)^5 * K :=
    le_mul_of_one_le_left hK0 (le_trans (by norm_num) h1024)
  have hE := Real.add_one_le_exp (Real.log ((d.val : ℕ) : ℝ) * (K / (m:ℝ)))
  have hX' : K * (m:ℝ)^5 ≤ Real.log ((d.val : ℕ) : ℝ) * (K / (m:ℝ)) := by
    rw [mul_comm K]
    exact hX
  refine ⟨⟨hm, cr_m_le_rpow m _ hL⟩, ?_, ?_, ?_, ?_⟩
  · apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hL0 (show (0:ℝ) ≤ Real.log ((d.val : ℕ) : ℝ) - 2 * (m:ℝ) by linarith)]
  · linarith [hE, hX, hm5', h1024]
  · linarith [hE, hX, hK5]
  · exact Real.exp_le_exp.mpr hX'
