module
public import Parisi.SingleTransfer.Statements.Comparison

namespace Parisi.SingleTransfer.Proofs

private theorem st_tri_core (θ K r M A x y u v : ℝ) (hθ : 0 < θ) (hr : 0 ≤ r)
    (hA : A ≤ θ⁻¹ * M) (huv : |u - v| ≤ θ * θ * r * A)
    (hux : |u - x| ≤ K * θ * r * M) (hvy : |v - y| ≤ K * θ * r * M) :
    |x - y| ≤ (1 + 2 * K) * θ * r * M := by
  have hθ0 : θ ≠ 0 := ne_of_gt hθ
  have hnn : 0 ≤ θ * θ * r := mul_nonneg (mul_nonneg hθ.le hθ.le) hr
  have h1 : θ * θ * r * A ≤ θ * θ * r * (θ⁻¹ * M) :=
    mul_le_mul_of_nonneg_left hA hnn
  have h2 : θ * θ * r * (θ⁻¹ * M) = θ * r * M := by
    calc θ * θ * r * (θ⁻¹ * M) = (θ * θ⁻¹) * (θ * r * M) := by ring
      _ = θ * r * M := by rw [mul_inv_cancel₀ hθ0, one_mul]
  have h3 : |u - v| ≤ θ * r * M := by linarith
  have hux' : |x - u| ≤ K * θ * r * M := by rw [abs_sub_comm]; exact hux
  have t1 : |x - v| ≤ |x - u| + |u - v| := abs_sub_le x u v
  have t2 : |x - y| ≤ |x - v| + |v - y| := abs_sub_le x v y
  linarith

public theorem StTriangle : Parisi.StTriangleStatement := by
  intro θ K r M A x y u v hθ hr hA huv hux hvy
  exact st_tri_core θ K r M A x y u v hθ hr hA huv hux hvy

end Parisi.SingleTransfer.Proofs
