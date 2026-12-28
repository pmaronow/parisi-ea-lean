module
public import Parisi.PinCoefficients.Statements.Expansion

namespace Parisi.PinCoefficients.Proofs

public theorem PCExpAmplitude : Parisi.PCExpAmplitudeStatement := by
  intro p d L B i e q c hmax
  have hcap : 0 ≤ Parisi.PC.capN p i B (q+1) e := by
    unfold Parisi.PC.capN
    exact Finset.sum_nonneg (fun A _ => pow_nonneg (abs_nonneg _) _)
  refine ⟨hcap, ?_⟩
  intro j A hA hs D v hv
  unfold Parisi.PC.expWeight
  have hP : 0 ≤ ∏ l, |c (D l).val| := Finset.prod_nonneg (fun l _ => abs_nonneg _)
  have hsign : |(-1:ℝ) ^ j| = 1 := by simp
  rw [abs_mul, abs_mul, hsign, one_mul, Finset.abs_prod]
  have hv' : |v| ≤ |c A| := le_trans hv (le_abs_self _)
  have hb := hmax j A hA hs D
  calc |v| * ∏ l, |c (D l).val| ≤ |c A| * ∏ l, |c (D l).val| :=
        mul_le_mul_of_nonneg_right hv' hP
    _ ≤ ∑ S ∈ B.powerset, |c S| ^ (q+1) := hb
    _ = Parisi.PC.capN p i B (q+1) e := rfl

end Parisi.PinCoefficients.Proofs
