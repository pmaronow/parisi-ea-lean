module
public import Parisi.NearFull.Statements.Selection

namespace Parisi.NearFull.Proofs

open Parisi.Local
open Set

private lemma weighted_ge_of_min {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (w f : ι → ℝ) (m : ℝ) (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, P i → m ≤ f i)
    (h1 : ∑ i, (if P i then w i else 0) = 1) :
    m ≤ ∑ i, (if P i then w i * f i else 0) := by
  have hle : ∑ i, (if P i then w i * m else 0) ≤ ∑ i, (if P i then w i * f i else 0) :=
    Finset.sum_le_sum fun i _ => by
      by_cases h : P i
      · simp only [h, ite_true]
        exact mul_le_mul_of_nonneg_left (hm i h) (hw i)
      · simp [h]
  have heq : ∑ i, (if P i then w i * m else 0) = m := by
    have e : ∑ i, (if P i then w i * m else 0) = (∑ i, (if P i then w i else 0)) * m := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [e, h1, one_mul]
  exact le_trans (le_of_eq heq.symm) hle

private lemma weight_nonneg {V : Type} [Fintype V] (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1)
    (s : Finset V) :
    0 ≤ bernoulliMass α s * s.card / (α * Fintype.card V) := by
  obtain ⟨h0, h1⟩ := hα
  have hb : 0 ≤ bernoulliMass α s := by
    unfold bernoulliMass
    exact mul_nonneg (pow_nonneg h0.le _) (pow_nonneg (by linarith) _)
  have hd : 0 ≤ α * (Fintype.card V : ℝ) := mul_nonneg h0.le (Nat.cast_nonneg _)
  exact div_nonneg (mul_nonneg hb (Nat.cast_nonneg _)) hd

public theorem nfMin : Parisi.nfMinStatement := by
  intro V _ _ α hα hmass f
  obtain ⟨x⟩ := ‹Nonempty V›
  have hfilt : (Finset.univ.filter (fun s : Finset V => s.Nonempty)).Nonempty :=
    ⟨{x}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty x⟩⟩
  obtain ⟨s0, hs0, hmin⟩ := Finset.exists_min_image _ f hfilt
  have hne : s0.Nonempty := (Finset.mem_filter.mp hs0).2
  refine ⟨s0, hne, ?_⟩
  have h1 : ∑ s : Finset V,
      (if s.Nonempty then bernoulliMass α s * s.card / (α * Fintype.card V) else 0) = 1 := by
    have e : ∑ s : Finset V,
        (if s.Nonempty then bernoulliMass α s * s.card / (α * Fintype.card V) else 0) =
        ∑ s : Finset V, (if s.Nonempty then
          bernoulliMass α s * s.card / (α * Fintype.card V) * (fun _ : Finset V => (1 : ℝ)) s
          else 0) :=
      Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
    rw [e]
    exact hmass
  unfold Parisi.Local.distinguished
  exact weighted_ge_of_min (fun s : Finset V => s.Nonempty)
    (fun s => bernoulliMass α s * s.card / (α * Fintype.card V)) f (f s0)
    (fun s => weight_nonneg α hα s)
    (fun s hs => hmin s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)) h1

end Parisi.NearFull.Proofs
