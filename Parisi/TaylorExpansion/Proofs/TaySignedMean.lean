module
public import Parisi.TaylorExpansion.Statements.Errors

namespace Parisi.TaylorExpansion.Proofs

open Parisi

private lemma bin_nonneg_signedMean (n k : ℕ) : 0 ≤ Parisi.Spatial.bin n k := by
  unfold Parisi.Spatial.bin
  exact Nat.cast_nonneg _

private lemma hasSum_mean_signedMean {d : Dim} {L : Side} (n : ℕ)
    (f : Torus d L → Torus d L → ℕ → ℝ) (g : Torus d L → Torus d L → ℝ)
    (hfg : ∀ x y, HasSum (fun k => Parisi.Spatial.bin n k * f x y k) (g x y)) :
    HasSum (fun k => Parisi.Spatial.bin n k * Parisi.mean (fun x => ∑ y, f x y k))
      (Parisi.mean (fun x => ∑ y, g x y)) := by
  have hx : ∀ x : Torus d L,
      HasSum (fun k => Parisi.Spatial.bin n k * ∑ y, f x y k) (∑ y, g x y) := by
    intro x
    have h : HasSum (fun k => ∑ y ∈ Finset.univ, Parisi.Spatial.bin n k * f x y k)
        (∑ y ∈ Finset.univ, g x y) :=
      hasSum_sum (fun y _ => hfg x y)
    have e : (fun k => Parisi.Spatial.bin n k * ∑ y, f x y k)
        = fun k => ∑ y ∈ Finset.univ, Parisi.Spatial.bin n k * f x y k := by
      funext k
      rw [Finset.mul_sum]
    rw [e]
    exact h
  have hX : HasSum (fun k => ∑ x ∈ Finset.univ, Parisi.Spatial.bin n k * ∑ y, f x y k)
      (∑ x ∈ Finset.univ, ∑ y, g x y) :=
    hasSum_sum (fun x _ => hx x)
  have hD := hX.div_const (Fintype.card (Torus d L) : ℝ)
  have e2 : (fun k => Parisi.Spatial.bin n k * Parisi.mean (fun x => ∑ y, f x y k))
      = fun k => (∑ x ∈ Finset.univ, Parisi.Spatial.bin n k * ∑ y, f x y k)
          / (Fintype.card (Torus d L) : ℝ) := by
    funext k
    unfold Parisi.mean
    beta_reduce
    rw [← mul_div_assoc, Finset.mul_sum]
  rw [e2]
  unfold Parisi.mean
  exact hD

public theorem TaySignedMean : Parisi.TaySignedMeanStatement := by
  intro d L n f g hfg c hsum hc
  have hS := hasSum_mean_signedMean n f g hfg
  have hbound : ∀ k, ‖Parisi.Spatial.bin n k * Parisi.mean (fun x => ∑ y, f x y k)‖
      ≤ Parisi.Spatial.bin n k * |Parisi.mean (fun x => ∑ y, f x y k)| := by
    intro k
    apply le_of_eq
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bin_nonneg_signedMean n k)]
  have hle := HasSum.norm_le_of_bounded hS hsum.hasSum hbound
  rw [Real.norm_eq_abs] at hle
  exact hle.trans hc

end Parisi.TaylorExpansion.Proofs
