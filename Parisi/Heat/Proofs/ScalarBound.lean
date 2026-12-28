module
public import Parisi.Heat.Statements.Scalar

namespace Parisi.Heat.Proofs

open MeasureTheory

private lemma integrable_exp_std (a : ℝ) :
    Integrable (fun z : ℝ => Real.exp (a * z)) Parisi.standard := by
  unfold Parisi.standard
  exact ProbabilityTheory.integrable_exp_mul_gaussianReal a

private lemma exp_abs_le_sum (D z : ℝ) :
    Real.exp (D * |z|) ≤ Real.exp (D * z) + Real.exp ((-D) * z) := by
  rcases abs_cases z with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
    linarith [Real.exp_pos ((-D) * z)]
  · rw [h, mul_neg, ← neg_mul]
    linarith [Real.exp_pos (D * z)]

private lemma pointwise_bound (C R t z : ℝ) (hC : 0 < C) (hR : 0 < R) (ht : |t| ≤ R) :
    (1 + |z|) * Real.exp (C * (1 + |t * z|)) ≤
      Real.exp (C * (1 + R) + 1) *
        (Real.exp ((C * (1 + R) + 1) * z) + Real.exp ((-(C * (1 + R) + 1)) * z)) := by
  have hz : 0 ≤ |z| := abs_nonneg z
  have htz : |t * z| ≤ R * |z| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ht hz
  have h1 : Real.exp (C * (1 + |t * z|)) ≤ Real.exp (C + C * R * |z|) := by
    apply Real.exp_le_exp.mpr
    have h2 := mul_le_mul_of_nonneg_left htz hC.le
    nlinarith
  have h2 : 1 + |z| ≤ Real.exp |z| := by
    linarith [Real.add_one_le_exp |z|]
  have h3 : (1 + |z|) * Real.exp (C * (1 + |t * z|)) ≤
      Real.exp |z| * Real.exp (C + C * R * |z|) :=
    mul_le_mul h2 h1 (Real.exp_pos _).le (Real.exp_pos _).le
  have h4 : Real.exp |z| * Real.exp (C + C * R * |z|) ≤
      Real.exp (C * (1 + R) + 1) * Real.exp ((C * (1 + R) + 1) * |z|) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hC.le hz, mul_nonneg (mul_nonneg hC.le hR.le) hz]
  have h5 : Real.exp (C * (1 + R) + 1) * Real.exp ((C * (1 + R) + 1) * |z|) ≤
      Real.exp (C * (1 + R) + 1) *
        (Real.exp ((C * (1 + R) + 1) * z) + Real.exp ((-(C * (1 + R) + 1)) * z)) :=
    mul_le_mul_of_nonneg_left (exp_abs_le_sum _ z) (Real.exp_pos _).le
  exact le_trans h3 (le_trans h4 h5)

public theorem ScalarBound : Parisi.Heat.ScalarBoundStatement := by
  intro C R hC hR
  refine ⟨fun z : ℝ =>
      Real.exp (C * (1 + R) + 1) *
        (Real.exp ((C * (1 + R) + 1) * z) + Real.exp ((-(C * (1 + R) + 1)) * z)),
    ?_, ?_⟩
  · exact ((integrable_exp_std (C * (1 + R) + 1)).add
      (integrable_exp_std (-(C * (1 + R) + 1)))).const_mul _
  · intro t ht z
    exact pointwise_bound C R t z hC hR ht

end Parisi.Heat.Proofs
