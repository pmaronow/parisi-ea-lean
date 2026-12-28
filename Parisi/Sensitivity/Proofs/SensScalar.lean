module
public import Parisi.Sensitivity.Statements.Basic

namespace Parisi.Sensitivity.Proofs

private lemma sq_le_one_of_abs_le_one_aux {x : ℝ} (h : |x| ≤ 1) : x ^ 2 ≤ 1 := by
  have h' := abs_le.mp h
  nlinarith [h'.1, h'.2]

private lemma abs_term_le_aux (c : ℝ) {f : ℝ → ℝ} (hf : ∀ x, |f x| ≤ 1) (x : ℝ) :
    |c * (1 - f x ^ 2)| ≤ |c| := by
  have h0 : 0 ≤ f x ^ 2 := sq_nonneg _
  have h1 : f x ^ 2 ≤ 1 := sq_le_one_of_abs_le_one_aux (hf x)
  have h2 : |1 - f x ^ 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  rw [abs_mul]
  calc |c| * |1 - f x ^ 2| ≤ |c| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
    _ = |c| := mul_one _

private lemma growth_aux (c : ℝ) {f : ℝ → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hd : ∀ x, HasDerivAt f (c * (1 - f x ^ 2)) x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |f x| + |deriv f x| ≤ Real.exp (C * (1 + |x|)) := by
  refine ⟨1 + |c|, by positivity, fun x => ?_⟩
  have hder : deriv f x = c * (1 - f x ^ 2) := (hd x).deriv
  have hA : |f x| ≤ 1 := hf x
  have hB : |deriv f x| ≤ |c| := by
    rw [hder]
    exact abs_term_le_aux c hf x
  have hX : 0 ≤ |x| := abs_nonneg x
  have hc : 0 ≤ 1 + |c| := by positivity
  have hy : 1 + |c| ≤ (1 + |c|) * (1 + |x|) := by
    nlinarith [mul_nonneg hc hX]
  have hexp := Real.add_one_le_exp ((1 + |c|) * (1 + |x|))
  linarith

public theorem SensScalar : Parisi.SensScalarStatement := by
  intro hG f c hf hd
  unfold Parisi.Contracts.GaussianStatement at hG
  obtain ⟨hIBPall, -⟩ := hG
  have hdiff : Differentiable ℝ f := fun x => (hd x).differentiableAt
  have hderiv : deriv f = fun x => c * (1 - f x ^ 2) := funext fun x => (hd x).deriv
  have hcont : Continuous (deriv f) := by
    rw [hderiv]
    exact continuous_const.mul (continuous_const.sub (hdiff.continuous.pow 2))
  have hC1 : ContDiff ℝ 1 f := contDiff_one_iff_deriv.mpr ⟨hdiff, hcont⟩
  obtain ⟨C, hCpos, hgrow⟩ := growth_aux c hf hd
  have key := (hIBPall f hC1 ⟨C, hCpos, hgrow⟩).2.2
  rw [key, hderiv]

end Parisi.Sensitivity.Proofs
