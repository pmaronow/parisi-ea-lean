module
public import Parisi.AuxPath.Statements.Aggregate

namespace Parisi.AuxPath.Proofs

open Parisi Parisi.AuxPath Parisi.Spatial

private lemma sum_swap_three {α β γ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (f : α → β → γ → ℝ) :
    ∑ x ∈ s, ∑ y ∈ t, ∑ k ∈ u, f x y k = ∑ k ∈ u, ∑ x ∈ s, ∑ y ∈ t, f x y k := by
  calc ∑ x ∈ s, ∑ y ∈ t, ∑ k ∈ u, f x y k
      = ∑ x ∈ s, ∑ k ∈ u, ∑ y ∈ t, f x y k :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ k ∈ u, ∑ x ∈ s, ∑ y ∈ t, f x y k := Finset.sum_comm

private lemma le_depth_of_mem_range {d : Dim} {k : ℕ}
    (hk : k ∈ Finset.range (levels d)) : k ≤ depth d := by
  rw [Finset.mem_range] at hk
  unfold levels at hk
  omega

public theorem auxPathCollect : Parisi.auxPathCollectStatement := by
  unfold Parisi.auxPathCollectStatement
  intro p d L havg hsum hcomp
  unfold Parisi.AuxPath.traceEq
  calc expect p .auxiliary ∅ (fun (σ : Config d L) => sizeSq (act (centered d L) (u σ 0 1)))
      = ∑ x, ∑ y, centered d L x y * expect p .auxiliary ∅ (fun σ => u σ 0 1 x * u σ 0 1 y) :=
        hsum
    _ = ∑ x, ∑ y, centered d L x y *
          ((∑ k ∈ Finset.range (levels d), pathMean p 1 (inserted p x y k)) / (levels d : ℝ)) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        have h := havg x y
        unfold Parisi.AuxPath.avgPairEq at h
        rw [h]
    _ = ∑ x, ∑ y, ∑ k ∈ Finset.range (levels d),
          centered d L x y * pathMean p 1 (inserted p x y k) / (levels d : ℝ) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
    _ = ∑ k ∈ Finset.range (levels d), ∑ x, ∑ y,
          centered d L x y * pathMean p 1 (inserted p x y k) / (levels d : ℝ) :=
        sum_swap_three _ _ _
          (fun x y k => centered d L x y * pathMean p 1 (inserted p x y k) / (levels d : ℝ))
    _ = ∑ k ∈ Finset.range (levels d),
          pathMean p 1 (fun (z : Inputs d L → ℝ) σ =>
            sizeSq (psiLevel p k z σ) + projectedTrace σ (levelCov p z k)) / (levels d : ℝ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hcomp k (le_depth_of_mem_range hk)]
        simp only [Finset.sum_div]
    _ = (∑ k ∈ Finset.range (levels d), pathMean p 1 (fun (z : Inputs d L → ℝ) σ =>
            sizeSq (psiLevel p k z σ) + projectedTrace σ (levelCov p z k))) / (levels d : ℝ) := by
        simp only [Finset.sum_div]

end Parisi.AuxPath.Proofs
