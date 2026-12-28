module
public import Parisi.Retention.Statements.Finite

namespace Parisi.Retention.Proofs

open Parisi.Local
open Set

private noncomputable def retWeight {V : Type} [Fintype V] [DecidableEq V]
    (α : ℝ) (s : Finset V) : ℝ :=
  if s.Nonempty then bernoulliMass α s * s.card / (α * Fintype.card V) else 0

private lemma distinguished_eq_weight {V : Type} [Fintype V] [DecidableEq V]
    (α : ℝ) (f : Finset V → ℝ) :
    distinguished α f = ∑ s : Finset V, retWeight α s * f s := by
  unfold distinguished retWeight
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s.Nonempty
  · simp [hs]
  · simp [hs]

private lemma retWeight_nonneg {V : Type} [Fintype V] [DecidableEq V] {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (s : Finset V) : 0 ≤ retWeight α s := by
  obtain ⟨h0, h1⟩ := hα
  unfold retWeight
  split_ifs
  · have hb : 0 ≤ bernoulliMass α s := by
      unfold bernoulliMass
      exact mul_nonneg (pow_nonneg h0.le _) (pow_nonneg (by linarith) _)
    have hd : 0 ≤ α * (Fintype.card V : ℝ) := mul_nonneg h0.le (Nat.cast_nonneg _)
    exact div_nonneg (mul_nonneg hb (Nat.cast_nonneg _)) hd
  · exact le_rfl

private lemma retWeight_empty {V : Type} [Fintype V] [DecidableEq V] (α : ℝ)
    (s : Finset V) (hs : ¬ s.Nonempty) : retWeight α s = 0 := by
  unfold retWeight
  simp [hs]

private lemma retWeight_sum {V : Type} [Fintype V] [DecidableEq V] (α : ℝ)
    (hmass : distinguished α (fun _ : Finset V => 1) = 1) :
    ∑ s : Finset V, retWeight α s = 1 := by
  rw [distinguished_eq_weight α (fun _ : Finset V => (1 : ℝ))] at hmass
  simp only [mul_one] at hmass
  exact hmass

private lemma retWeight_affine {V : Type} [Fintype V] [DecidableEq V] (α a B : ℝ)
    (r : Finset V → ℝ) (hsum : ∑ s : Finset V, retWeight α s = 1) :
    ∑ s : Finset V, retWeight α s * (a + B * (1 + r s)) =
      a + B * (1 + ∑ s : Finset V, retWeight α s * r s) := by
  have e : ∀ s : Finset V, retWeight α s * (a + B * (1 + r s)) =
      a * retWeight α s + B * retWeight α s + B * (retWeight α s * r s) :=
    fun s => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  ring

public theorem retentionAverageOrder : Parisi.retentionAverageOrderStatement := by
  intro V _ _ _ α hα hmass a B f g r hyp
  have hsum : ∑ s : Finset V, retWeight α s = 1 := retWeight_sum α hmass
  have hf0 : ∀ s : Finset V, 0 ≤ retWeight α s * f s := by
    intro s
    by_cases hs : s.Nonempty
    · exact mul_nonneg (retWeight_nonneg hα s) (hyp s hs).1
    · rw [retWeight_empty α s hs, zero_mul]
  have hfg : ∀ s : Finset V, retWeight α s * f s ≤ retWeight α s * g s := by
    intro s
    by_cases hs : s.Nonempty
    · exact mul_le_mul_of_nonneg_left (hyp s hs).2.1 (retWeight_nonneg hα s)
    · rw [retWeight_empty α s hs, zero_mul, zero_mul]
  have hgr : ∀ s : Finset V,
      retWeight α s * g s ≤ retWeight α s * (a + B * (1 + r s)) := by
    intro s
    by_cases hs : s.Nonempty
    · exact mul_le_mul_of_nonneg_left (hyp s hs).2.2 (retWeight_nonneg hα s)
    · rw [retWeight_empty α s hs, zero_mul, zero_mul]
  rw [distinguished_eq_weight α f, distinguished_eq_weight α g,
    distinguished_eq_weight α r]
  refine ⟨Finset.sum_nonneg fun s _ => hf0 s, Finset.sum_le_sum fun s _ => hfg s, ?_⟩
  calc ∑ s : Finset V, retWeight α s * g s
      ≤ ∑ s : Finset V, retWeight α s * (a + B * (1 + r s)) :=
        Finset.sum_le_sum fun s _ => hgr s
    _ = a + B * (1 + ∑ s : Finset V, retWeight α s * r s) :=
        retWeight_affine α a B r hsum

end Parisi.Retention.Proofs
