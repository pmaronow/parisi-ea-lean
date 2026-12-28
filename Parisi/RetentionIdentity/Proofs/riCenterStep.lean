module
public import Parisi.RetentionIdentity.Statements.Statistics

namespace Parisi.RetentionIdentity.Proofs

private theorem riCenteredOfParts
    (h1 : Parisi.riMarkOneStatement)
    (h2 : Parisi.riLinearMeanStatement)
    (h3 : Parisi.riLinearSquareStatement) : Parisi.riCenteredStatement := by
  intro V _ _ a ha i x hx
  have hone : ∑ s, Parisi.riMark a i s = 1 := h1 V a ha i
  have hmean : (∑ s, Parisi.riMark a i s * Parisi.riLinear a s x) = ∑ j, x j :=
    h2 V a ha i x hx
  have hsq : (∑ s, Parisi.riMark a i s * Parisi.riLinear a s x ^ 2) =
      (∑ j, x j) ^ 2 + (1 - a) / a * ∑ j, x j ^ 2 :=
    h3 V a ha i x hx
  have expand : ∀ s : Finset V,
      Parisi.riMark a i s * (Parisi.riLinear a s x - 1) ^ 2 =
        Parisi.riMark a i s * Parisi.riLinear a s x ^ 2
          - 2 * (Parisi.riMark a i s * Parisi.riLinear a s x) + Parisi.riMark a i s :=
    fun s => by ring
  rw [Finset.sum_congr rfl (fun s _ => expand s), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hone, hmean, hsq]
  ring

public theorem riCenterStep : Parisi.riCenterStepStatement := by
  intro h1 h2 h3
  exact riCenteredOfParts h1 h2 h3

end Parisi.RetentionIdentity.Proofs
