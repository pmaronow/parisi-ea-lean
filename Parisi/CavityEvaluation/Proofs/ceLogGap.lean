module
public import Parisi.CavityEvaluation.Statements.Sample

namespace Parisi.CavityEvaluation.Proofs

private theorem ceLogGap_oneSided (u a : ℝ) (hu : 0 < u) (ha : 0 < a) :
    Real.log u - Real.log a ≤ (u - a) * a⁻¹ := by
  have hdiv : 0 < u / a := div_pos hu ha
  have h1 : Real.log (u / a) ≤ u / a - 1 := Real.log_le_sub_one_of_pos hdiv
  have h2 : Real.log (u / a) = Real.log u - Real.log a :=
    Real.log_div hu.ne' ha.ne'
  have hinv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  have h3 : u / a - 1 = (u - a) * a⁻¹ := by
    rw [div_eq_mul_inv]
    linear_combination hinv
  rw [← h2]
  rw [← h3]
  exact h1

private theorem ceLogGap_bound (u a : ℝ) (hu : 0 < u) (ha : 0 < a) :
    Real.log u - Real.log a ≤ |u - a| * (u⁻¹ + a⁻¹) := by
  have h1 : Real.log u - Real.log a ≤ (u - a) * a⁻¹ := ceLogGap_oneSided u a hu ha
  have h2 : (u - a) * a⁻¹ ≤ |u - a| * a⁻¹ :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (inv_nonneg.2 ha.le)
  have hu' : 0 ≤ u⁻¹ := inv_nonneg.2 hu.le
  have ha' : 0 ≤ a⁻¹ := inv_nonneg.2 ha.le
  have h3 : |u - a| * a⁻¹ ≤ |u - a| * (u⁻¹ + a⁻¹) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  linarith

public theorem ceLogGap : Parisi.ceLogGapStatement := by
  intro u a hu ha
  have h1 : Real.log u - Real.log a ≤ |u - a| * (u⁻¹ + a⁻¹) :=
    ceLogGap_bound u a hu ha
  have h2 : Real.log a - Real.log u ≤ |u - a| * (u⁻¹ + a⁻¹) := by
    have h := ceLogGap_bound a u ha hu
    rw [abs_sub_comm a u, add_comm a⁻¹ u⁻¹] at h
    exact h
  rw [abs_le]
  constructor <;> linarith

end Parisi.CavityEvaluation.Proofs
