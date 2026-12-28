module
public import Parisi.SwapRemainder.Statements.Split

public section
namespace Parisi

theorem sRPairing_of_split (hs : SRSplitStatement) (hd : SRDominatedStatement)
    (hc : SRCompareStatement) : SRPairingStatement := by
  intro X inst a p q D H hD hH hp hq hpoint hmass U V
  obtain ⟨u, v, hsum, hu, hup, hum, hv, hvq, hvm⟩ := hs X a p q D H hD hp hq hpoint hmass
  refine (hc X a u v q D hsum hv hvq U V).trans ?_
  have h₁ := hd X u p D H hD hH hp hu hup hum U
  have h₂ := hd X v q D H hD hH hq hv hvq hvm V
  rw [mul_add D (H * _) _, ← mul_assoc, mul_add]
  exact add_le_add (add_le_add h₁ h₂) le_rfl

end Parisi
