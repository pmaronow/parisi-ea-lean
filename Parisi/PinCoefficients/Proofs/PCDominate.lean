module
public import Parisi.PinCoefficients.Statements.Integration

namespace Parisi.PinCoefficients.Proofs

public theorem PCDominate : Parisi.PCDominateStatement := by
  intro hexp p d L B F W hF hpos i q hq y hy hτ e
  have hb := (hexp p d L B i F hF).2 q hq y hy hτ e
  have key : Parisi.PC.shifted p i B F W y e - Parisi.PC.low p i B F W q y e
      = Parisi.Spatial.likelihood p B e.1 * W e.1 *
        (Parisi.PC.value p i B F (Parisi.PC.move (Parisi.PC.scaleAt p B y) e) -
          ∑ β ∈ Parisi.PC.box B q, Parisi.PC.tau d ^ (∑ x, β x) * Parisi.PC.mono β y *
            Parisi.PC.mono β (Parisi.PC.field p B e) * Parisi.Spatial.coeff p i B F β e) := by
    simp only [Parisi.PC.shifted, Parisi.PC.low, Parisi.PC.wc, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun β _ => by ring
  have hL : 0 ≤ Parisi.Spatial.likelihood p B e.1 := (hpos e.1).le
  rw [key, abs_mul, abs_mul, abs_of_pos (hpos e.1)]
  have h1 := mul_le_mul_of_nonneg_left hb (mul_nonneg hL (abs_nonneg (W e.1)))
  refine le_of_le_of_eq h1 ?_
  unfold Parisi.PC.major
  ring

end Parisi.PinCoefficients.Proofs
