module
public import Parisi.AuxLevel.Statements.Isolation

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private lemma depth_term_diff (k N : ℕ) (hk : k ≤ N) (c : ℝ) :
    (if k ≤ N then c else 0) - (if k + 1 ≤ N then c else 0) =
      if k = N then c else 0 := by
  by_cases h : k = N
  · subst h
    simp [show ¬ (k + 1 ≤ k) by omega]
  · have h1 : k + 1 ≤ N := by omega
    simp [hk, h1, h]

private lemma level_term_diff (k m : ℕ) (G : ℝ) :
    (if k ≤ m then G else 0) - (if k + 1 ≤ m then G else 0) =
      if m = k then G else 0 := by
  by_cases hm : m = k
  · subst hm
    simp [show ¬ (m + 1 ≤ m) by omega]
  · by_cases h1 : k ≤ m
    · have h2 : k + 1 ≤ m := by omega
      simp [h1, h2, hm]
    · have h2 : ¬ (k + 1 ≤ m) := by omega
      simp [h1, h2, hm]

private lemma level_sum_diff (n k : ℕ) (hk : k < n) (G : ℕ → ℝ) :
    (∑ m ∈ Finset.range n, if k ≤ m then G m else 0) -
      (∑ m ∈ Finset.range n, if k + 1 ≤ m then G m else 0) = G k := by
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (fun m _ => level_term_diff k m (G m))]
  simp [Finset.mem_range, hk]

public theorem ALScoreDiff : Parisi.ALScoreDiffStatement := by
  intro p d L k hk σ x z
  unfold Parisi.alScore
  have h1 := depth_term_diff k (Parisi.Spatial.depth d)
    hk (Real.sqrt (Parisi.Spatial.delta d) * Parisi.sign (σ x))
  have hlt : k < Parisi.Spatial.levels d := by
    unfold Parisi.Spatial.levels
    omega
  have h2 : (∑ m ∈ Finset.range (Parisi.Spatial.levels d),
        if k ≤ m then Parisi.Spatial.levelGradient p z m x else 0) -
      (∑ m ∈ Finset.range (Parisi.Spatial.levels d),
        if k + 1 ≤ m then Parisi.Spatial.levelGradient p z m x else 0) =
      Parisi.Spatial.levelGradient p z k x :=
    level_sum_diff _ k hlt (fun m => Parisi.Spatial.levelGradient p z m x)
  linear_combination h1 - (Real.sqrt (Parisi.Spatial.delta d) /
    (Parisi.Spatial.levels d : ℝ)) * h2

end Parisi.AuxLevel.Proofs
