module
public import Parisi.Branch.Statements.Limit

namespace Parisi.Branch.Proofs

private theorem estimates_of_residual (ε c J K : ℝ) (A B S : ℂ) (hε : 0 < ε) (hc : 0 < c)
    (hB : ‖B‖ ≤ J) (hR : ‖S - A - (↑(ε*c) : ℂ) * B‖ ≤ K*ε^2) :
    Parisi.Branch.estimates ε c J K A B S := by
  have hp : 0 ≤ ε * c := le_of_lt (mul_pos hε hc)
  have hX : ‖(↑(ε*c) : ℂ) * B‖ = ε * c * ‖B‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp]
  have hXJ : ε * c * ‖B‖ ≤ ε * c * J := mul_le_mul_of_nonneg_left hB hp
  unfold Parisi.Branch.estimates
  refine ⟨?_, ?_⟩
  ·
    have h1 : ‖A‖ ≤ ‖S - (↑(ε*c) : ℂ) * B‖ + ‖S - A - (↑(ε*c) : ℂ) * B‖ := by
      calc ‖A‖ = ‖(S - (↑(ε*c) : ℂ) * B) - (S - A - (↑(ε*c) : ℂ) * B)‖ := by
            congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    have h2 : ‖S - (↑(ε*c) : ℂ) * B‖ ≤ ‖S‖ + ‖(↑(ε*c) : ℂ) * B‖ := norm_sub_le _ _
    linarith
  ·
    have h1 : ‖(↑(ε*c) : ℂ) * B‖ ≤ ‖S - A‖ + ‖S - A - (↑(ε*c) : ℂ) * B‖ := by
      calc ‖(↑(ε*c) : ℂ) * B‖
            = ‖(S - A) - (S - A - (↑(ε*c) : ℂ) * B)‖ := by
            congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    have h2 : ‖S - A‖ ≤ ‖S‖ + ‖A‖ := norm_sub_le _ _
    linarith

public theorem BranchTriangle : Parisi.BranchTriangleStatement := by
  unfold Parisi.BranchTriangleStatement
  intro ε c J K A B S hε hc hB hR
  exact estimates_of_residual ε c J K A B S hε hc hB hR

end Parisi.Branch.Proofs
