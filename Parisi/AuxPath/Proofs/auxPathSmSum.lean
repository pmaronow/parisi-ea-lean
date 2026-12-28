module
public import Parisi.AuxPath.Statements.Smooth

namespace Parisi.AuxPath.Proofs

open Parisi Parisi.Spatial Set
open scoped ContDiff

private theorem convexOn_sum_range_aux {E : Type} [AddCommGroup E] [Module ℝ E]
    (g : ℕ → E → ℝ) (hg : ∀ k, ConvexOn ℝ univ (g k)) (n : ℕ) :
    ConvexOn ℝ univ (fun z => ∑ k ∈ Finset.range n, g k z) := by
  induction n with
  | zero => simpa using convexOn_const (0 : ℝ) convex_univ
  | succ n ih =>
    have h : (fun z => ∑ k ∈ Finset.range (n + 1), g k z) =
        (fun z => ∑ k ∈ Finset.range n, g k z) + g n := by
      funext z
      simp [Finset.sum_range_succ]
    rw [h]
    exact ih.add (hg n)

private theorem convexOn_div_aux {E : Type} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hf : ConvexOn ℝ univ f) :
    ConvexOn ℝ univ (fun z => f z / c) := by
  have h : (fun z => f z / c) = fun z => c⁻¹ • f z := by
    funext z
    simp [div_eq_inv_mul]
  rw [h]
  exact hf.smul (inv_nonneg.2 hc)

private theorem convexOn_neg_clm_aux {E : Type} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] (b : E →L[ℝ] ℝ) : ConvexOn ℝ univ (fun z => -b z) := by
  exact LinearMap.convexOn (-(b : E →ₗ[ℝ] ℝ)) convex_univ

public theorem auxPathSmSum : Parisi.auxPathSmSumStatement := by
  intro p d L s hJ hLin σ
  obtain ⟨hA, hBlin⟩ := hLin
  choose A hA using hA
  obtain ⟨b, hb⟩ := hBlin σ

  have hJ' : ∀ k : ℕ, auxPathSmBounded (auxPathSmBack d L s (depth d - k)) ∧
      ConvexOn ℝ univ (auxPathSmBack d L s (depth d - k)) :=
    fun k => hJ (depth d - k) (Nat.sub_le _ _)

  have hterm : ∀ (z : Inputs d L → ℝ) (k : ℕ),
      levelFun p z s k (fun a => s * pathAt (pathPart z) k a) =
        auxPathSmBack d L s (depth d - k) (A k z) := by
    intro z k
    rw [hA k z]
    rfl

  have hsum : ∀ z : Inputs d L → ℝ, pathLog p s z σ =
      b z - (∑ k ∈ Finset.range (levels d), auxPathSmBack d L s (depth d - k) (A k z)) /
        (levels d : ℝ) := by
    intro z
    have hsumEq : ∑ k ∈ Finset.range (levels d),
        levelFun p z s k (fun a => s * pathAt (pathPart z) k a) =
        ∑ k ∈ Finset.range (levels d), auxPathSmBack d L s (depth d - k) (A k z) :=
      Finset.sum_congr rfl fun k _ => hterm z k
    rw [hb z, ← hsumEq]
    rfl
  have hfun : (fun z => -pathLog p s z σ) = fun z =>
      -b z + ∑ k ∈ Finset.range (levels d),
        auxPathSmBack d L s (depth d - k) (A k z) / (levels d : ℝ) := by
    funext z
    rw [hsum z, Finset.sum_div]
    ring
  rw [hfun]
  refine ⟨?_, ?_⟩
  · have hs : ContDiff ℝ ∞ (fun z => ∑ k ∈ Finset.range (levels d),
        auxPathSmBack d L s (depth d - k) (A k z) / (levels d : ℝ)) :=
      ContDiff.sum fun k _ =>
        ((And.left (hJ' k).1).comp_continuousLinearMap (g := A k)).div_const _
    exact (ContinuousLinearMap.contDiff b).neg.add hs
  · have hcv : ∀ k : ℕ, ConvexOn ℝ univ
        (fun z => auxPathSmBack d L s (depth d - k) (A k z) / (levels d : ℝ)) := by
      intro k
      have h1 := (And.right (hJ' k)).comp_linearMap (A k).toLinearMap
      rw [Set.preimage_univ] at h1
      exact convexOn_div_aux (Nat.cast_nonneg _) h1
    exact (convexOn_neg_clm_aux b).add
      (convexOn_sum_range_aux _ hcv (levels d))

end Parisi.AuxPath.Proofs
