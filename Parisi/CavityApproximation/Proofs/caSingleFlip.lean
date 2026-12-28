module
public import Parisi.CavityApproximation.Statements.Shape

namespace Parisi.CavityApproximation.Proofs

private lemma caSingleFlip_cosh_prod (h x : ℝ) :
    Real.cosh (h + x) * Real.cosh (h - x) = Real.cosh h ^ 2 + Real.sinh x ^ 2 := by
  rw [Real.cosh_add, Real.cosh_sub]
  have h1 : Real.cosh h ^ 2 - Real.sinh h ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq h
  have h2 : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  linear_combination (Real.sinh x) ^ 2 * h1 + (Real.cosh h) ^ 2 * h2

public theorem caSingleFlip : Parisi.caSingleFlipStatement := by
  unfold Parisi.caSingleFlipStatement
  intro h x
  have hc : 0 < Real.cosh h := Real.cosh_pos h
  have hA : 0 < Real.cosh (h + x) := Real.cosh_pos _
  have e : h + -x = h - x := by ring
  have hprod := caSingleFlip_cosh_prod h x
  have hsq : 0 ≤ Real.sinh x ^ 2 := sq_nonneg _
  refine ⟨?_, ?_⟩
  · unfold Parisi.caU
    exact div_pos hA hc
  · unfold Parisi.caU
    rw [e, inv_div, div_le_div_iff₀ hA hc]
    nlinarith [hprod, hsq]

end Parisi.CavityApproximation.Proofs
