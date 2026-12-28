module
public import Parisi.RetentionIdentity.Statements.Sampling

namespace Parisi.RetentionIdentity.Proofs

open Parisi
open Parisi.Local

private lemma ite_erase_eq {V : Type} [DecidableEq V] (a : ℝ) (i : V) (s : Finset V) (j : V)
    (hj : j ≠ i) :
    (if j ∈ s.erase i then a else 1 - a) = (if j ∈ s then a else 1 - a) := by
  by_cases h : j ∈ s
  · simp [Finset.mem_erase, hj, h]
  · simp [Finset.mem_erase, h]

private lemma riOmit_erase {V : Type} [Fintype V] [DecidableEq V] (a : ℝ) (i : V) (s : Finset V) :
    riOmit a i (s.erase i) = riOmit a i s := by
  unfold riOmit
  exact Finset.prod_congr rfl (fun j hj => ite_erase_eq a i s j (Finset.ne_of_mem_erase hj))

private lemma prod_split_at {V : Type} [Fintype V] [DecidableEq V] (a : ℝ) (i : V) (t : Finset V) :
    (∏ j : V, (if j ∈ t then a else 1 - a)) = (if i ∈ t then a else 1 - a) * riOmit a i t := by
  unfold riOmit
  exact (Finset.mul_prod_erase Finset.univ (fun j : V => if j ∈ t then a else 1 - a)
    (Finset.mem_univ i)).symm

public theorem riFactorStep : Parisi.riFactorStepStatement := by
  unfold riFactorStepStatement riMassProductStatement riFactorsStatement
  intro h V _ _ a i s hi
  have hA := prod_split_at a i s
  have hA' : (∏ j : V, (if j ∈ s then a else 1 - a)) = a * riOmit a i s := by
    simpa [hi] using hA
  have hn : i ∉ s.erase i := by simp
  have hB := prod_split_at a i (s.erase i)
  have hB' : (∏ j : V, (if j ∈ s.erase i then a else 1 - a)) =
      (1 - a) * riOmit a i (s.erase i) := by
    simpa [hn] using hB
  have hC : riOmit a i (s.erase i) = riOmit a i s := riOmit_erase a i s
  have hD : bernoulliMass a s = ∏ j : V, (if j ∈ s then a else 1 - a) := h V a s
  have hE : bernoulliMass a (s.erase i) = ∏ j : V, (if j ∈ s.erase i then a else 1 - a) :=
    h V a (s.erase i)
  refine ⟨hC, hD.trans hA', ?_⟩
  have hG : bernoulliMass a (s.erase i) = (1 - a) * riOmit a i (s.erase i) := hE.trans hB'
  rw [hG, hC]

end Parisi.RetentionIdentity.Proofs
