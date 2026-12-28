module
public import Parisi.CavityApproximation.Statements.Square

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory

public theorem caSquareCombine : Parisi.caSquareCombineStatement := by
  intro hExp hArith m n hnm μ h A B K hn hAK hB hK hmix
  have hmpos : 0 < m := lt_of_lt_of_le hn hnm
  obtain ⟨hI1, hV1⟩ := hmix n n hnm hnm hn le_rfl
  obtain ⟨hI2, hV2⟩ := hmix n m hnm (le_refl m) hn hnm
  obtain ⟨hI3, hV3⟩ := hmix m m (le_refl m) (le_refl m) hmpos le_rfl
  obtain ⟨hE1, hE2⟩ := hExp (Parisi.CaVec m) μ (Parisi.caHead hnm h)
    (Parisi.caHead (le_refl m) h) hI1 hI2 hI3
  obtain ⟨hA1, hA2⟩ := hArith n m hn hnm A B K hAK hB hK
  have hsq : (∫ y, (Parisi.caHead hnm h y - Parisi.caHead (le_refl m) h y) ^ 2 ∂μ)
      = (1 / (n : ℝ) - 1 / (m : ℝ)) * (A - B) := by
    rw [hE2, hV1, hV2, hV3]
    exact hA1
  have hbound : (∫ y, (Parisi.caHead hnm h y - Parisi.caHead (le_refl m) h y) ^ 2 ∂μ)
      ≤ K / (n : ℝ) :=
    hsq.le.trans hA2
  have hcaSq : Parisi.caSq μ (fun y => Parisi.caHead hnm h y - Parisi.caHead (le_refl m) h y)
      (K / (n : ℝ)) :=
    ⟨hE1, hbound⟩
  exact ⟨hcaSq, hsq⟩

end Parisi.CavityApproximation.Proofs
