module
public import Parisi.ExchangeScore.Statements.Trace

namespace Parisi.ExchangeScore.Proofs

open Finset

private theorem sum_swap_pairs {ι : Type} (s : Finset ι) (n : ℕ) (F : ι → ℕ → ℕ → ℝ) :
    ∑ j ∈ s, ∑ b ∈ range n, ∑ a ∈ range b, F j a b =
      ∑ b ∈ range n, ∑ a ∈ range b, ∑ j ∈ s, F j a b := by
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

private theorem sum_swap_single {ι : Type} (s : Finset ι) (n : ℕ) (F : ι → ℕ → ℝ) :
    ∑ j ∈ s, ∑ a ∈ range n, F j a = ∑ a ∈ range n, ∑ j ∈ s, F j a :=
  Finset.sum_comm

private theorem weighted_xsPairs {ι : Type} (s : Finset ι) (n : ℕ) (c : ι → ℝ)
    (P : ι → ℕ → ℕ → ℝ) :
    ∑ j ∈ s, c j * Parisi.xsPairs n (P j) =
      Parisi.xsPairs n (fun a b => ∑ j ∈ s, c j * P j a b) := by
  have hX : ∀ j, c j * (∑ b ∈ range n, ∑ a ∈ range b, P j a b) =
      ∑ b ∈ range n, ∑ a ∈ range b, c j * P j a b := by
    intro j
    simp only [Finset.mul_sum]
  have hY : ∀ j, c j * (∑ a ∈ range n, P j a n) = ∑ a ∈ range n, c j * P j a n := by
    intro j
    rw [Finset.mul_sum]
  have hpt : ∀ j ∈ s, c j * Parisi.xsPairs n (P j) =
      (∑ b ∈ range n, ∑ a ∈ range b, c j * P j a b)
        - (n : ℝ) * (∑ a ∈ range n, c j * P j a n)
        + (((n + 1).choose 2 : ℕ) : ℝ) * (c j * P j n (n + 1)) := by
    intro j _
    rw [← hX j, ← hY j]
    unfold Parisi.xsPairs
    ring
  rw [Finset.sum_congr rfl hpt]
  unfold Parisi.xsPairs
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_swap_pairs, sum_swap_single]

private theorem xsPairs_const_mul (n : ℕ) (k : ℝ) (P : ℕ → ℕ → ℝ) :
    Parisi.xsPairs n (fun a b => k * P a b) = k * Parisi.xsPairs n P := by
  have e1 : ∑ b ∈ range n, ∑ a ∈ range b, k * P a b =
      k * ∑ b ∈ range n, ∑ a ∈ range b, P a b := by
    simp only [Finset.mul_sum]
  have e2 : ∑ a ∈ range n, k * P a n = k * ∑ a ∈ range n, P a n := by
    rw [Finset.mul_sum]
  unfold Parisi.xsPairs
  rw [e1, e2]
  ring

public theorem XsBlockSum : Parisi.XsBlockSumStatement := by
  intro d L p x s hc n U σ
  have hS : ∑ j, Parisi.xsSlope p x s j *
      Parisi.xsPairs n (fun a b => Parisi.feature (σ a) j * Parisi.feature (σ b) j) =
        p.t * Parisi.Spatial.score n x s σ := by
    calc
      _ = Parisi.xsPairs n (fun a b =>
            ∑ j, Parisi.xsSlope p x s j * (Parisi.feature (σ a) j * Parisi.feature (σ b) j)) :=
          weighted_xsPairs _ n _ _
      _ = Parisi.xsPairs n (fun a b => p.t * Parisi.Spatial.pairScore x s σ a b) :=
          congrArg (Parisi.xsPairs n) (funext fun a => funext fun b => hc σ a b)
      _ = p.t * Parisi.Spatial.score n x s σ := xsPairs_const_mul n p.t _
  have hB : ∀ j, Parisi.xsSlope p x s j * Parisi.xsBlock n j U σ =
      U σ * (Parisi.xsSlope p x s j *
        Parisi.xsPairs n (fun a b => Parisi.feature (σ a) j * Parisi.feature (σ b) j)) := by
    intro j
    unfold Parisi.xsBlock
    ring
  rw [Finset.sum_congr rfl (fun j _ => hB j), ← Finset.mul_sum, hS]
  ring

end Parisi.ExchangeScore.Proofs
