module
public import Parisi.RetentionIdentity.Statements.Edges

namespace Parisi.RetentionIdentity.Proofs

private lemma sum_eq_card_mul_mean {V : Type} [Fintype V] [Nonempty V] (a : V → ℝ) :
    ∑ x, a x = (Fintype.card V : ℝ) * Parisi.mean a := by
  have hc : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold Parisi.mean
  field_simp

private lemma ordered_sum_split {V : Type} [Fintype V] (t : ℝ) (K : Parisi.Profile V)
    (Q : V → V → ℝ) :
    ∑ i, ∑ j, t * K i j * (1 - Q i j) =
      t * ∑ i, ∑ j, K i j - t * ∑ i, ∑ j, K i j * Q i j := by
  have key : ∀ i j, t * K i j * (1 - Q i j) = t * K i j - t * (K i j * Q i j) := by
    intro i j
    ring
  simp only [key, Finset.sum_sub_distrib, Finset.mul_sum]

public theorem riCorrectionStep : Parisi.riCorrectionStepStatement := by
  unfold Parisi.riCorrectionStepStatement
  intro hOrd hTrace
  unfold Parisi.riRateCorrectionStatement
  intro V _ _ _ p K hK
  have hO := hOrd V p K hK
  have hT := hTrace p V K hK
  have hsplit := ordered_sum_split p.t K (Parisi.Local.pairQ p K)
  have hrow : ∑ i, ∑ j, K i j =
      (Fintype.card V : ℝ) * Parisi.mean (Parisi.Local.row K) :=
    sum_eq_card_mul_mean (Parisi.Local.row K)
  have htrace : ∑ i, ∑ j, K i j * Parisi.Local.pairQ p K i j =
      (Fintype.card V : ℝ) * Parisi.Local.first p K := by
    rw [hT]
    exact sum_eq_card_mul_mean (fun i => ∑ j, K i j * Parisi.Local.pairQ p K i j)
  rw [hsplit, hrow, htrace] at hO
  unfold Parisi.Local.correction
  linear_combination hO / 2

end Parisi.RetentionIdentity.Proofs
