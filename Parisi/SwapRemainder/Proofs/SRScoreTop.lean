module
public import Parisi.SwapRemainder.Statements.Score

namespace Parisi.SwapRemainder.Proofs

private theorem srTop_term (q u P : ℝ) (hq : 0 ≤ q) (hu : |u| ≤ 1) (hP : 0 ≤ P) :
    q * |u| * P ≤ q * P :=
  mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hq hu) hP

public theorem SRScoreTop : Parisi.SRScoreTopStatement := by
  intro hmean d L H m x s U E B hm hU _hfin hmom
  obtain ⟨hB, hall⟩ := hmom
  have hpos : 0 < 2 * m := by omega
  refine ⟨hB, ?_⟩
  intro q hq hrep a a' ha
  refine hmean (Parisi.SRTuple d L H) (2 * m) (fun z => q z * |U (Parisi.sRFill z)|)
    (fun r z => Parisi.Spatial.row s (a r) (a' r) (Parisi.sRFill z) x) B hpos
    (fun z => mul_nonneg (hq z) (abs_nonneg _)) ?_
  intro r hr
  obtain ⟨hlt, hlt2⟩ := ha r hr
  have hF := (hall H (a r) (a' r) hlt hlt2).1
  have hE := (hall H (a r) (a' r) hlt hlt2).2
  rw [hrep _ hF] at hE
  exact le_trans
    (Finset.sum_le_sum fun z _ =>
      srTop_term (q z) (U (Parisi.sRFill z))
        (|Parisi.Spatial.row s (a r) (a' r) (Parisi.sRFill z) x| ^ (2 * m))
        (hq z) (hU (Parisi.sRFill z)) (pow_nonneg (abs_nonneg _) _))
    hE

end Parisi.SwapRemainder.Proofs
