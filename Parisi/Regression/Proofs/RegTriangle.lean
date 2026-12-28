module
public import Parisi.Regression.Statements.Bounds

namespace Parisi.Regression.Proofs

private theorem regTri_norm_three (x y z : ℂ) :
    ‖z‖ ≤ ‖x‖ + ‖x - y‖ + ‖y - z‖ := by
  have hz : z = x - (x - y) - (y - z) := by ring
  calc ‖z‖ = ‖x - (x - y) - (y - z)‖ := by rw [← hz]
    _ ≤ ‖x - (x - y)‖ + ‖y - z‖ := norm_sub_le _ _
    _ ≤ (‖x‖ + ‖x - y‖) + ‖y - z‖ := by
        gcongr
        exact norm_sub_le _ _
    _ = ‖x‖ + ‖x - y‖ + ‖y - z‖ := by ring

public theorem RegTriangle : Parisi.RegTriangleStatement := by
  unfold Parisi.RegTriangleStatement
  intro x y z a b d e l u v r h hd hx hxy hyz hh
  have h1 : ‖z‖ ≤ ‖x‖ + ‖x - y‖ + ‖y - z‖ := regTri_norm_three x y z
  have h2 : d * h ≤ d * (a + v * r) := mul_le_mul_of_nonneg_left hh hd
  have h3 : e * (b + l * r) + u * r + d * (a + v * r)
      = d * a + e * b + (e * l + u + d * v) * r := by ring
  linarith [h1, hx, hxy, hyz, h2, h3]

end Parisi.Regression.Proofs
