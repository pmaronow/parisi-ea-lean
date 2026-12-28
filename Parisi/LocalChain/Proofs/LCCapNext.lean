module
public import Parisi.LocalChain.Statements.Offset

namespace Parisi.LocalChain.Proofs

private theorem lcCap_of_pos (d : Dim) (L : Side) (j : ℕ) (hj : 0 < j)
    (b : Parisi.Torus d L) :
    Parisi.lcCap j b = 2 ^ j / (4 * (d.val : ℝ)) := by
  have hj0 : j ≠ 0 := by omega
  unfold Parisi.lcCap
  simp [hj0]

public theorem LCCapNext : Parisi.LCCapNextStatement := by
  unfold Parisi.LCCapNextStatement
  intro d L c b j hj hc
  have hK : (0 : ℝ) ≤ 2 ^ j / (4 * (d.val : ℝ)) := by positivity
  have hsum : ∑ t, |c t| * Parisi.lcCap j (b - t)
      = (∑ t, |c t|) * (2 ^ j / (4 * (d.val : ℝ))) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun t _ => by rw [lcCap_of_pos d L j hj])
  rw [hsum]
  have hsucc : Parisi.lcCap (j + 1) b = 2 * (2 ^ j / (4 * (d.val : ℝ))) := by
    rw [lcCap_of_pos d L (j + 1) (by omega) b]
    ring
  rw [hsucc]
  exact mul_le_mul_of_nonneg_right hc hK

end Parisi.LocalChain.Proofs

public theorem Parisi.LCCapNext : Parisi.LCCapNextStatement :=
  Parisi.LocalChain.Proofs.LCCapNext
