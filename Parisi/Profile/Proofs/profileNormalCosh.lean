module
public import Parisi.Profile.Statements.Bounds

namespace Parisi.Profile.Proofs

open MeasureTheory ProbabilityTheory

private lemma expMean_gaussian (v : ℝ) (hv : 0 ≤ v) (t : ℝ) :
    ∫ y, Real.exp (t * y) ∂gaussianReal 0 v.toNNReal = Real.exp (v * t ^ 2 / 2) := by
  have h : mgf id (gaussianReal 0 v.toNNReal) t
      = Real.exp (0 * t + (v.toNNReal : ℝ) * t ^ 2 / 2) := by
    rw [mgf_id_gaussianReal]
  rw [Real.coe_toNNReal v hv, zero_mul, zero_add] at h
  rw [← h]
  rfl

private lemma expMean_pos (v : ℝ) (hv : 0 ≤ v) :
    ∫ y, Real.exp (1 * y) ∂gaussianReal 0 v.toNNReal = Real.exp (v / 2) ∧
    ∫ y, Real.exp ((-1) * y) ∂gaussianReal 0 v.toNNReal = Real.exp (v / 2) := by
  constructor
  · rw [expMean_gaussian v hv 1]
    congr 1
    ring
  · rw [expMean_gaussian v hv (-1)]
    congr 1
    ring

private lemma cosh_two_split (h y : ℝ) :
    2 * Real.cosh (h + y) =
      Real.exp h * Real.exp (1 * y) + Real.exp (-h) * Real.exp ((-1) * y) := by
  rw [one_mul, neg_one_mul, Real.cosh_eq, Real.exp_add]
  have e2 : Real.exp (-(h + y)) = Real.exp (-h) * Real.exp (-y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e2]
  ring

public theorem profileNormalCosh : Parisi.profileNormalCoshStatement := by
  unfold Parisi.profileNormalCoshStatement
  intro v hv h
  have hfun : (fun y => 2 * Real.cosh (h + y))
      = fun y => Real.exp h * Real.exp (1 * y) + Real.exp (-h) * Real.exp ((-1) * y) := by
    funext y
    exact cosh_two_split h y
  have I1 : Integrable (fun y => Real.exp (1 * y)) (gaussianReal 0 v.toNNReal) :=
    integrable_exp_mul_gaussianReal 1
  have I2 : Integrable (fun y => Real.exp ((-1) * y)) (gaussianReal 0 v.toNNReal) :=
    integrable_exp_mul_gaussianReal (-1)
  obtain ⟨M1, M2⟩ := expMean_pos v hv
  rw [hfun]
  refine ⟨?_, ?_⟩
  · exact (I1.const_mul (Real.exp h)).add (I2.const_mul (Real.exp (-h)))
  · rw [integral_add (I1.const_mul (Real.exp h)) (I2.const_mul (Real.exp (-h))),
      integral_const_mul, integral_const_mul, M1, M2, Real.cosh_eq]
    ring

end Parisi.Profile.Proofs
