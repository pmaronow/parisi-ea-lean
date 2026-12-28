module
public import Parisi.PinCoefficients.Statements.Basic

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory

private lemma exp_linear_eq_ofReal (I : Type) [Fintype I] (a : I → ℝ) :
    (fun z : I → ℝ => Complex.exp (∑ i, ((a i : ℝ) : ℂ) * ((z i : ℝ) : ℂ))) =
      fun z : I → ℝ => (((Real.exp (∑ i, a i * z i)) : ℝ) : ℂ) := by
  funext z
  rw [Complex.ofReal_exp]
  congr 1
  simp [Complex.ofReal_sum, Complex.ofReal_mul]

private lemma gauss_value_ofReal (I : Type) [Fintype I] (a : I → ℝ) :
    Complex.exp ((∑ i, ((a i : ℝ) : ℂ) ^ 2) / 2) =
      (((Real.exp ((∑ i, a i ^ 2) / 2)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]
  congr 1
  simp [Complex.ofReal_sum, Complex.ofReal_div]

public theorem PCRealPart : Parisi.PCRealPartStatement := by
  intro H
  unfold Parisi.PCNormalStatement
  intro I _ a
  have h : Integrable (fun z : I → ℝ => Complex.exp (∑ i, ((a i : ℝ) : ℂ) * ((z i : ℝ) : ℂ)))
        (iid I).toMeasure ∧
      (∫ z : I → ℝ, Complex.exp (∑ i, ((a i : ℝ) : ℂ) * ((z i : ℝ) : ℂ)) ∂(iid I).toMeasure) =
        Complex.exp ((∑ i, ((a i : ℝ) : ℂ) ^ 2) / 2) :=
    H I (fun i => ((a i : ℝ) : ℂ))
  have hf := exp_linear_eq_ofReal I a
  have hg := gauss_value_ofReal I a
  have hC : Integrable (fun z : I → ℝ => (((Real.exp (∑ i, a i * z i)) : ℝ) : ℂ))
      (iid I).toMeasure := by
    rw [← hf]
    exact h.1
  have hint : Integrable (fun z : I → ℝ => Real.exp (∑ i, a i * z i)) (iid I).toMeasure := by
    have hr := hC.re
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hr
  have hval : (∫ z : I → ℝ, (((Real.exp (∑ i, a i * z i)) : ℝ) : ℂ) ∂(iid I).toMeasure) =
      (((Real.exp ((∑ i, a i ^ 2) / 2)) : ℝ) : ℂ) := by
    rw [← hg, ← hf]
    exact h.2
  refine ⟨hint, ?_⟩
  have key := integral_re hC
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at key
  rw [key, hval, Complex.ofReal_re]

end Parisi.PinCoefficients.Proofs
