module
public import Parisi.RetentionIdentity.Statements.Sampling

namespace Parisi.RetentionIdentity.Proofs

private theorem sum_card_weight_eq {ι : Type} [DecidableEq ι] (a : ℝ) (T : Finset ι) :
    ∑ t ∈ T.powerset, a ^ t.card * (1 - a) ^ (T.card - t.card) * (t.card : ℝ)
      = a * (T.card : ℝ) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    have hcard : (insert x T).card = T.card + 1 := Finset.card_insert_of_notMem hx
    have h1 : ∑ t ∈ T.powerset, a ^ t.card * (1 - a) ^ ((insert x T).card - t.card) * (t.card : ℝ)
        = (1 - a) * ∑ t ∈ T.powerset, a ^ t.card * (1 - a) ^ (T.card - t.card) * (t.card : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hle : t.card ≤ T.card := Finset.card_le_card (Finset.mem_powerset.mp ht)
      rw [hcard, show T.card + 1 - t.card = (T.card - t.card) + 1 by omega]
      ring
    have h2 : ∑ t ∈ T.powerset, a ^ (insert x t).card * (1 - a) ^ ((insert x T).card - (insert x t).card)
          * ((insert x t).card : ℝ)
        = a * ∑ t ∈ T.powerset, a ^ t.card * (1 - a) ^ (T.card - t.card) * (t.card : ℝ)
          + a * ∑ t ∈ T.powerset, a ^ t.card * (1 - a) ^ (T.card - t.card) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hx' : x ∉ t := fun h => hx (Finset.mem_powerset.mp ht h)
      have hle : t.card ≤ T.card := Finset.card_le_card (Finset.mem_powerset.mp ht)
      rw [Finset.card_insert_of_notMem hx', hcard,
        show T.card + 1 - (t.card + 1) = T.card - t.card by omega]
      push_cast
      ring
    have hM : ∑ t ∈ T.powerset, a ^ t.card * (1 - a) ^ (T.card - t.card) = 1 := by
      rw [Finset.sum_pow_mul_eq_add_pow a (1 - a) T, show a + (1 - a) = 1 by ring, one_pow]
    rw [Finset.sum_powerset_insert hx, h1, h2, hM, ih, hcard]
    push_cast
    ring

private theorem bernoulli_card_sum (V : Type) [Fintype V] [DecidableEq V] (a : ℝ) :
    ∑ s : Finset V, Parisi.Local.bernoulliMass a s * (s.card : ℝ)
      = a * (Fintype.card V : ℝ) := by
  have h := sum_card_weight_eq a (Finset.univ : Finset V)
  rw [Finset.powerset_univ, Finset.card_univ] at h
  unfold Parisi.Local.bernoulliMass
  exact h

public theorem riBiasOneStep : Parisi.riBiasOneStepStatement := by
  intro _ _
  unfold Parisi.riNormalizeStatement
  intro V _ _ _ a ha
  have hn : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hmain : Parisi.Local.distinguished a (fun _ : Finset V => (1 : ℝ))
      = ∑ s : Finset V, Parisi.Local.bernoulliMass a s * (s.card : ℝ) / (a * (Fintype.card V : ℝ)) := by
    unfold Parisi.Local.distinguished
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s.Nonempty
    · simp [hs]
    · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hs0
      simp
  rw [hmain, ← Finset.sum_div, bernoulli_card_sum V a, div_self (mul_ne_zero ha.ne' hn)]

end Parisi.RetentionIdentity.Proofs
