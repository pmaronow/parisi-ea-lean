module
public import Parisi.AuxLevel.Statements.Isolation

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private theorem gradient_sum_eq_cross {p : Parameters} {d : Dim} {L : Side}
    (hC : alCancel p d L) (j k : ℕ) (σ : ALSpin d L) (z : ALInput d L) :
    (∑ x, alF p j σ x z * levelGradient p z k x) = alCross p j k z σ :=
  hC j σ z (levelGradient p z k)

private theorem terminal_sum_zero {p : Parameters} {d : Dim} {L : Side}
    (hT : alTerminal p d L) (j : ℕ) (σ : ALSpin d L) (z : ALInput d L) :
    (∑ x, alF p j σ x z * sign (σ x)) = 0 :=
  hT j σ z

public theorem ALSignedScore : Parisi.ALSignedScoreStatement := by
  intro p d L hC hT hD
  unfold Parisi.alSignedScore
  intro k hk j σ z
  unfold Parisi.alScoreDiff at hD
  have hc := gradient_sum_eq_cross hC j k σ z
  have ht := terminal_sum_zero hT j σ z
  by_cases h : k = depth d
  · have hsum : ∀ x, alF p j σ x z * (alScore p k σ x z - alScore p (k+1) σ x z) =
        Real.sqrt (delta d) * (alF p j σ x z * sign (σ x)) -
          Real.sqrt (delta d) / levels d * (alF p j σ x z * levelGradient p z k x) := by
      intro x
      rw [hD k hk σ x z]
      simp only [h, ↓reduceIte]
      ring
    rw [Finset.sum_congr rfl (fun x _ => hsum x), Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ht, hc]
    ring
  · have hsum : ∀ x, alF p j σ x z * (alScore p k σ x z - alScore p (k+1) σ x z) =
        -(Real.sqrt (delta d) / levels d * (alF p j σ x z * levelGradient p z k x)) := by
      intro x
      rw [hD k hk σ x z]
      simp only [h, ↓reduceIte]
      ring
    rw [Finset.sum_congr rfl (fun x _ => hsum x), Finset.sum_neg_distrib,
      ← Finset.mul_sum, hc]
    ring

end Parisi.AuxLevel.Proofs
