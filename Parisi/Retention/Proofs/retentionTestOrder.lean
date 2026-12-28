module
public import Parisi.Retention.Statements.Selection

namespace Parisi.Retention.Proofs

open Parisi.Local

private lemma distinguished_eq_weighted {V : Type} [Fintype V] [DecidableEq V] (α : ℝ)
    (f : Finset V → ℝ) :
    Parisi.Local.distinguished α f =
      ∑ s : Finset V, (if s.Nonempty then
        bernoulliMass α s * s.card / (α * Fintype.card V) else 0) * f s := by
  unfold Parisi.Local.distinguished
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : s.Nonempty <;> simp [h]

private lemma weight_nonneg' {V : Type} [Fintype V] [DecidableEq V] (α : ℝ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (s : Finset V) :
    0 ≤ (if s.Nonempty then bernoulliMass α s * s.card / (α * Fintype.card V) else 0) := by
  split_ifs
  · obtain ⟨h0, h1⟩ := hα
    have hb : 0 ≤ bernoulliMass α s := by
      unfold bernoulliMass
      exact mul_nonneg (pow_nonneg h0.le _) (pow_nonneg (sub_nonneg.mpr h1.le) _)
    exact div_nonneg (mul_nonneg hb (Nat.cast_nonneg _)) (mul_nonneg h0.le (Nat.cast_nonneg _))
  · exact le_refl 0

private lemma weighted_order {ι : Type} [Fintype ι] (P : ι → Prop) (w f g : ι → ℝ)
    (τ M c : ℝ) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, ¬ P i → w i = 0) (hsum : ∑ i, w i = 1)
    (hpt : ∀ i, P i → τ * f i ≤ c + M * g i) :
    τ * ∑ i, w i * f i ≤ c + M * ∑ i, w i * g i := by
  have key : ∀ i, w i * (τ * f i) ≤ w i * (c + M * g i) := by
    intro i
    by_cases h : P i
    · exact mul_le_mul_of_nonneg_left (hpt i h) (hw i)
    · rw [hz i h]
      simp
  have hs : ∑ i, w i * (τ * f i) ≤ ∑ i, w i * (c + M * g i) :=
    Finset.sum_le_sum fun i _ => key i
  have e1 : ∑ i, w i * (τ * f i) = τ * ∑ i, w i * f i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, w i * (c + M * g i) = c + M * ∑ i, w i * g i := by
    have h2 : ∑ i, w i * (c + M * g i) = c * ∑ i, w i + M * ∑ i, w i * g i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2, hsum, mul_one]
  rw [← e1, ← e2]
  exact hs

public theorem retentionTestOrder : Parisi.retentionTestOrderStatement := by
  intro V _ _ _ α hα hmass f g τ M c hpt
  rw [distinguished_eq_weighted] at hmass
  simp only [mul_one] at hmass
  rw [distinguished_eq_weighted α f, distinguished_eq_weighted α g]
  exact weighted_order (fun s : Finset V => s.Nonempty)
    (fun s => if s.Nonempty then bernoulliMass α s * s.card / (α * Fintype.card V) else 0)
    f g τ M c
    (fun s => weight_nonneg' α hα s)
    (fun s hs => by simp [show ¬ s.Nonempty from hs])
    hmass
    (fun s hs => hpt s hs)

end Parisi.Retention.Proofs
