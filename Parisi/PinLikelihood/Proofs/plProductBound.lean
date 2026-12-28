module
public import Parisi.PinLikelihood.Statements.Moments

namespace Parisi.PinLikelihood.Proofs

public theorem plProductBound : Parisi.plProductBoundStatement := by
  unfold Parisi.plProductBoundStatement
  intro hsite hroot V _ r q M hq hr hsmall hsum
  have hterm : ∀ y, 0 ≤ Parisi.plMoment q (r y) ∧
      Parisi.plMoment q (r y) ≤ Real.exp (q ^ 2 * r y ^ 2) :=
    fun y => hsite hroot q (r y) hq (hr y).1 (hr y).2 (hsmall y)
  calc (∏ y, Parisi.plMoment q (r y))
      ≤ ∏ y, Real.exp (q ^ 2 * r y ^ 2) :=
        Finset.prod_le_prod₀ (fun y _ => (hterm y).1) (fun y _ => (hterm y).2)
    _ = Real.exp (∑ y, q ^ 2 * r y ^ 2) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp M := Real.exp_le_exp.mpr hsum

end Parisi.PinLikelihood.Proofs
