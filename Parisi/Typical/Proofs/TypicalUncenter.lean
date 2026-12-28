module
public import Parisi.Typical.Statements.Tests

namespace Parisi.Typical.Proofs

open MeasureTheory

private theorem ofReal_integral_mul_eq (P : Law Arr) (G H : Arr → ℝ) :
    ((∫ R, G R * H R ∂P.toMeasure : ℝ) : ℂ) =
      ∫ R, (G R : ℂ) * (H R : ℂ) ∂P.toMeasure := by
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_mul]

private theorem ofReal_integral_eq (P : Law Arr) (H : Arr → ℝ) :
    ((∫ R, H R ∂P.toMeasure : ℝ) : ℂ) = ∫ R, (H R : ℂ) ∂P.toMeasure := by
  rw [integral_complex_ofReal]

public theorem TypicalUncenter : Parisi.TypicalUncenterStatement := by
  intro hexp P G H hG hH hcov
  have hHc : Continuous (fun R => (H R : ℂ)) := Complex.continuous_ofReal.comp hH
  have key := hexp Arr P G (fun R => (H R : ℂ)) hG hHc
  rw [key] at hcov
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ofReal_integral_mul_eq P G H, ofReal_integral_eq P H]
  exact sub_eq_zero.mp hcov

end Parisi.Typical.Proofs
