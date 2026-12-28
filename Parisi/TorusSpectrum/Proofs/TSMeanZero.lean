module
public import Parisi.TorusSpectrum.Statements.Rank

namespace Parisi.TorusSpectrum.Proofs

private theorem sum_stdAddChar_eq_zero (N : ℕ) [NeZero N] [Fact (1 < N)] :
    ∑ a : ZMod N, ZMod.stdAddChar a = (0 : ℂ) := by
  have h := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar (N := N))) (1 : ZMod N)
    (ZMod.isPrimitive_stdAddChar N)
  simpa only [mul_one, one_ne_zero, ite_false, Nat.cast_zero] using h

public theorem TSMeanZero : Parisi.TSMeanZeroStatement := by
  unfold Parisi.TSMeanZeroStatement
  intro L
  have : Fact (1 < L.val) := ⟨by have := L.property; omega⟩
  have hc : ∑ a : ZMod L.val, ZMod.stdAddChar a = (0 : ℂ) :=
    sum_stdAddChar_eq_zero L.val
  have hre := congrArg Complex.re hc
  rw [Complex.re_sum, Complex.zero_re] at hre
  exact hre

end Parisi.TorusSpectrum.Proofs
