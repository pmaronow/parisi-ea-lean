module
public import Parisi.GrowingComparison.Statements.Close

namespace Parisi.GrowingComparison.Proofs

private theorem gcUnpin_core (x y Q Q' K R E e : ℝ) (hK : 0 ≤ K)
    (hx : x ≤ 4*K*Q+e) (hQ' : Q' ≤ 4*K*y+e)
    (hQ : Q ≤ Q'+9*K^2*R*(x+y)+11*E) :
    x ≤ 36*K^3*R*x + ((16*K^2+36*K^3*R)*y+4*K*e+44*K*E+e) := by
  have h4K : (0 : ℝ) ≤ 4*K := by linarith
  have h1 : 4*K*Q ≤ 4*K*(Q'+9*K^2*R*(x+y)+11*E) :=
    mul_le_mul_of_nonneg_left hQ h4K
  have h2 : 4*K*Q' ≤ 4*K*(4*K*y+e) :=
    mul_le_mul_of_nonneg_left hQ' h4K
  nlinarith [h1, h2, hx]

public theorem gcUnpin : Parisi.gcUnpinStatement := by
  intro x y Q Q' K R E e hK hx hQ' hQ
  exact gcUnpin_core x y Q Q' K R E e hK hx hQ' hQ

end Parisi.GrowingComparison.Proofs
