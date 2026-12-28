module
public import Parisi.SwapRemainder.Statements.OddTail

namespace Parisi.SwapRemainder.Proofs

open Parisi.Spatial

private lemma sro_row_cs {X : Type} [Fintype X] (m c : X → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hm : ∑ y, m y ^ 2 ≤ a ^ 2) :
    ∑ y, |m y| * |c y| ≤ a * Real.sqrt (∑ y, c y ^ 2) := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset X) (fun y => |m y|) (fun y => |c y|)
  simp only [sq_abs] at h1
  have h2 : Real.sqrt (∑ y, m y ^ 2) ≤ a := Real.sqrt_le_iff.mpr ⟨ha, hm⟩
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))

private lemma sro_shift_sum {d : Dim} {L : Side} (b s : Torus d L) (G : Test d L) (c : ℝ)
    (σ : Config d L) :
    ∑ y, (c - oneSwap b s y G σ) ^ 2 =
      ∑ z, (c - swapTest z (z + s) G σ) ^ 2 :=
  Equiv.sum_comp (Equiv.addRight b) (fun z => (c - swapTest z (z + s) G σ) ^ 2)

public theorem SROddRows : Parisi.SROddRowsStatement := by
  intro d L M F b s σ a hM
  have hrow : ∀ x, ∑ y, |M x y| * |F σ x - oneSwap b s y (fun τ => F τ x) σ| ≤
      a * Real.sqrt (∑ z, (F σ x - swapTest z (z + s) (fun τ => F τ x) σ) ^ 2) := by
    intro x
    rw [← sro_shift_sum b s (fun τ => F τ x) (F σ x) σ]
    exact sro_row_cs (M x) (fun y => F σ x - oneSwap b s y (fun τ => F τ x) σ) a hM.1 (hM.2 x)
  unfold sROddRowSum sROddOscAt
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => hrow x

end Parisi.SwapRemainder.Proofs
