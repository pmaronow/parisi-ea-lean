module
public import Parisi.PinCoefficients.Statements.Conclusion

namespace Parisi.PinCoefficients.Proofs

private theorem pcdecay_sqrt_le_self {D : ℝ} (hD : 4 ≤ D) : Real.sqrt D ≤ D := by
  have h0 : 0 ≤ D := by linarith
  have hs : Real.sqrt D ^ 2 = D := Real.sq_sqrt h0
  have hn : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
  have h2 : 2 ≤ Real.sqrt D := by nlinarith
  nlinarith

private theorem pcdecay_core (D : ℝ) (q : ℕ) (hD : 4 ≤ D) (hq : (q:ℝ) ≤ Real.sqrt D) :
    Real.exp (-(D^5) / 8) ≤ Real.exp (-(D^2)) ^ (q+1) := by
  have hs : Real.sqrt D ≤ D := pcdecay_sqrt_le_self hD
  have hq' : (q:ℝ) + 1 ≤ 2 * D := by linarith
  have hD2 : 0 ≤ D^2 := by positivity
  have hD3 : 0 ≤ D^3 := by positivity
  have hD16 : 16 ≤ D^2 := by nlinarith
  have h1 : ((q:ℝ)+1) * D^2 ≤ 2 * D^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hq' hD2]
  have h2 : 16 * D^3 ≤ D^5 := by
    nlinarith [mul_le_mul_of_nonneg_left hD16 hD3]
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith [h1, h2]

public theorem PCDecay : Parisi.PCDecayStatement := by
  intro d q hD hq
  unfold Parisi.PC.tau
  exact pcdecay_core (Real.log (d.val : ℝ)) q hD hq

end Parisi.PinCoefficients.Proofs
