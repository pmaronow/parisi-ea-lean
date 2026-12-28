module
public import Parisi.Regression.Statements.Bounds

namespace Parisi.Regression.Proofs

private theorem regMeanTransfer_aux (S P B : ℂ) (mu lam c : ℝ)
    (h1 : P = (lam : ℂ)) (h2 : B = S - (mu : ℂ)) (h3 : ‖S - P‖ ≤ c) :
    |mu - lam| ≤ ‖B‖ + c := by
  have key : ((mu - lam : ℝ) : ℂ) = (S - P) - B := by
    rw [h1, h2]
    push_cast
    ring
  have hn : |mu - lam| = ‖((mu - lam : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have htri : ‖(S - P) - B‖ ≤ ‖S - P‖ + ‖B‖ := norm_sub_le _ _
  rw [hn, key]
  linarith

public theorem RegMeanTransfer : Parisi.RegMeanTransferStatement := by
  unfold Parisi.RegMeanTransferStatement
  intro p C s n F ω M h1 h2 h3
  exact regMeanTransfer_aux _ _ _ _ _ _ h1 h2 h3

end Parisi.Regression.Proofs
