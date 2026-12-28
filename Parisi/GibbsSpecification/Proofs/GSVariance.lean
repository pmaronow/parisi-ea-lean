module
public import Parisi.GibbsSpecification.Statements.Projection

namespace Parisi.GibbsSpecification.Proofs

open MeasureTheory ProbabilityTheory Set

public theorem GSVariance : Parisi.GSVarianceStatement := by
  intro hd p d V _ e b
  have hb : Sym2.mk b.val.out.1 b.val.out.2 = b.val := Quot.out_eq b.val
  have hmem : b.val ∈ range (gsPair e) ↔ b.val.out.2 - b.val.out.1 ∈ range (gsSigned e) := by
    have h0 := hd d V e b.val.out.1 b.val.out.2
    rw [hb] at h0
    exact h0
  show gaussianReal 0 (Real.toNNReal (p.t * gsK e (b.val.out.2 - b.val.out.1))) = _
  unfold gsK
  by_cases h : b.val.out.2 - b.val.out.1 ∈ range (gsSigned e)
  · have h' : b.val ∈ range (gsPair e) := hmem.2 h
    simp only [h, h', ↓reduceIte, div_eq_mul_inv]
  · have h' : b.val ∉ range (gsPair e) := fun hh => h (hmem.1 hh)
    simp only [h, h', ↓reduceIte, mul_zero, Real.toNNReal_zero, gaussianReal_zero_var]

end Parisi.GibbsSpecification.Proofs
