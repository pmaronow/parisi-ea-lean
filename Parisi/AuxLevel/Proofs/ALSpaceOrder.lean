module
public import Parisi.AuxLevel.Statements.Spatial

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

public theorem ALSpaceOrder : Parisi.ALSpaceOrderStatement := by
  intro p d L hmix hH
  obtain ⟨w, hw, hsum⟩ := hmix

  have hL : expect p .auxiliary ∅ (fun σ => sizeSq (gradHi d L σ)) =
      ∑ q, w q * sizeSq (alHigh (Parisi.Spatial.unit d L) (alPair q)) :=
    hsum (fun q => sizeSq (alHigh (Parisi.Spatial.unit d L) (alPair q)))

  have hR : alMass p d L =
      ∑ q, w q * sizeSq (act (centered d L) (alPair q)) :=
    hsum (fun q => sizeSq (act (centered d L) (alPair q)))
  rw [hL, hR, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  calc w q * sizeSq (alHigh (Parisi.Spatial.unit d L) (alPair q))
      ≤ w q * (4 * sizeSq (act (centered d L) (alPair q))) :=
        mul_le_mul_of_nonneg_left (hH (alPair q)) (hw q)
    _ = 4 * (w q * sizeSq (act (centered d L) (alPair q))) := by ring

end Parisi.AuxLevel.Proofs
