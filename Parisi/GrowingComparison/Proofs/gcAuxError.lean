module
public import Parisi.GrowingComparison.Statements.Close

namespace Parisi.GrowingComparison.Proofs

set_option maxHeartbeats 400000 in

private theorem gcAux_core (K R y E e : ℝ) (hK : 128 ≤ K) (hR : R ≤ 1) (hy : 0 ≤ y)
    (hye : y ≤ e) (heE : e ≤ E) :
    (16*K^2+36*K^3*R)*y+4*K*e+44*K*E+e ≤ 101*K^3*E := by
  have hK1 : (1:ℝ) ≤ K := by linarith
  have hK0 : (0:ℝ) ≤ K := by linarith
  have hK3 : (0:ℝ) ≤ K^3 := by positivity
  have hE0 : (0:ℝ) ≤ E := le_trans (le_trans hy hye) heE
  have hyE : y ≤ E := le_trans hye heE
  have hK2 : K^2 ≤ K^3 := pow_le_pow_right₀ hK1 (by norm_num)
  have hKK3 : K ≤ K^3 := le_self_pow₀ hK1 (by norm_num)
  have hK3one : (1:ℝ) ≤ K^3 := one_le_pow₀ hK1

  have hRK : 36*K^3*R ≤ 36*K^3 := by nlinarith
  have hR' : 36*K^3*R*y ≤ 36*K^3*y := mul_le_mul_of_nonneg_right hRK hy

  have hA1 : K^2*y ≤ K^3*E := mul_le_mul hK2 hyE hy hK3
  have hA : 16*K^2*y ≤ 16*K^3*E := by linarith

  have hB : 36*K^3*y ≤ 36*K^3*E := mul_le_mul_of_nonneg_left hyE (by positivity)

  have hC1 : K*e ≤ K*E := mul_le_mul_of_nonneg_left heE hK0
  have hC2 : K*E ≤ K^3*E := mul_le_mul_of_nonneg_right hKK3 hE0

  have hD : K*E ≤ K^3*E := hC2

  have hF : E ≤ K^3*E := by nlinarith
  linarith [hR', hA, hB, hC1, hC2, hD, hF]

public theorem gcAuxError : Parisi.gcAuxErrorStatement := by
  unfold Parisi.gcAuxErrorStatement
  intro K R y E e hK hR hy hye heE
  exact gcAux_core K R y E e hK hR hy hye heE

end Parisi.GrowingComparison.Proofs
