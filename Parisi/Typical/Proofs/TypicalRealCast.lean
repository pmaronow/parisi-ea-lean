module
public import Parisi.Typical.Statements.Tests

namespace Parisi.Typical.Proofs

private theorem realContrast_continuous (n : ℕ) (f : C(Signed, ℝ)) :
    Continuous (Parisi.Typical.realContrast n f) := by
  unfold Parisi.Typical.realContrast
  have hent : ∀ i : ℕ, Continuous (fun R : Arr => f (R 0 i)) := fun i =>
    f.continuous.comp ((continuous_apply i).comp (continuous_apply 0))
  exact (continuous_const.mul (hent n)).sub (continuous_finsetSum _ (fun i _ => hent i))

private theorem realContrast_eq_contrast (n : ℕ) (f : C(Signed, ℝ)) (R : Arr) :
    Parisi.Typical.contrast n (Parisi.Typical.asComplex f) R =
      (Parisi.Typical.realContrast n f R : ℂ) := by
  unfold Parisi.Typical.contrast Parisi.Typical.realContrast Parisi.Typical.asComplex
  simp only [ContinuousMap.coe_mk, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_sum]

public theorem TypicalRealCast : Parisi.TypicalRealCastStatement := by
  intro n f
  exact ⟨realContrast_continuous n f, realContrast_eq_contrast n f⟩

end Parisi.Typical.Proofs
