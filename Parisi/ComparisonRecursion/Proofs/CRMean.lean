module
public import Parisi.ComparisonRecursion.Statements.Path
import Mathlib.Analysis.Calculus.MeanValue

namespace Parisi.ComparisonRecursion.Proofs

open Set

private lemma cr_segment_bound (g h : ℝ → ℝ) (C : ℝ)
    (hg : ∀ θ ∈ Icc (0:ℝ) 1, HasDerivWithinAt g (h θ) (Icc (0:ℝ) 1) θ)
    (hh : ∀ θ ∈ Icc (0:ℝ) 1, |h θ| ≤ C) :
    ∀ θ ∈ Icc (0:ℝ) 1, |g θ - g 0| ≤ C * θ := by
  have hbound : ∀ x ∈ Ico (0:ℝ) 1, ‖h x‖ ≤ C := fun x hx => by
    rw [Real.norm_eq_abs]
    exact hh x (Ico_subset_Icc_self hx)
  intro θ hθ
  have key := norm_image_sub_le_of_norm_deriv_le_segment' hg hbound θ hθ
  rw [Real.norm_eq_abs, sub_zero] at key
  exact key

private lemma cr_level_bound (f : ℕ → ℝ → ℝ) (q : ℕ) (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hd : ∀ j < q, ∀ θ ∈ Icc (0:ℝ) 1, HasDerivWithinAt (f j) (f (j+1) θ) (Icc 0 1) θ)
    (hX' : ∀ j, 1 ≤ j → j < q → |f j 0| ≤ X)
    (hq : ∀ θ ∈ Icc (0:ℝ) 1, |f q θ| ≤ Y) :
    ∀ m : ℕ, ∀ j : ℕ, 1 ≤ j → j + m = q →
      ∀ θ ∈ Icc (0:ℝ) 1, |f j θ| ≤ Y + (m:ℝ) * X := by
  intro m
  induction m with
  | zero =>
    intro j _ hjm θ hθ
    have hjq : j = q := by omega
    subst hjq
    simpa using hq θ hθ
  | succ m ih =>
    intro j hj1 hjm θ hθ
    have hjlt : j < q := by omega
    have hup : j + 1 + m = q := by omega
    have hnext : ∀ x ∈ Icc (0:ℝ) 1, |f (j+1) x| ≤ Y + (m:ℝ) * X :=
      fun x hx => ih (j+1) (by omega) hup x hx
    have hseg := cr_segment_bound (f j) (f (j+1)) (Y + (m:ℝ) * X)
      (hd j hjlt) hnext θ hθ
    have h0 : |f j 0| ≤ X := hX' j hj1 hjlt
    obtain ⟨hθ0, hθ1⟩ := hθ
    have hC : 0 ≤ Y + (m:ℝ) * X := add_nonneg hY (mul_nonneg (Nat.cast_nonneg m) hX)
    have hprod : (Y + (m:ℝ) * X) * θ ≤ Y + (m:ℝ) * X :=
      mul_le_of_le_one_right hC hθ1
    have htri : |f j θ| ≤ |f j θ - f j 0| + |f j 0| := by
      have := abs_add_le (f j θ - f j 0) (f j 0)
      simpa using this
    push_cast
    nlinarith [hseg, htri, h0, hprod]

private lemma cr_mean_aux (f : ℕ → ℝ → ℝ) (q : ℕ) (X Y : ℝ)
    (hq1 : 1 ≤ q) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hd : ∀ j < q, ∀ θ ∈ Icc (0:ℝ) 1, HasDerivWithinAt (f j) (f (j+1) θ) (Icc 0 1) θ)
    (hX' : ∀ j, 1 ≤ j → j < q → |f j 0| ≤ X)
    (hq : ∀ θ ∈ Icc (0:ℝ) 1, |f q θ| ≤ Y) :
    |f 0 1 - f 0 0| ≤ Y + q * X := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hlev : ∀ θ ∈ Icc (0:ℝ) 1, |f 1 θ| ≤ Y + (r:ℝ) * X :=
    cr_level_bound f (r+1) X Y hX hY hd hX' hq r 1 le_rfl (by omega)
  have hd0 : ∀ θ ∈ Icc (0:ℝ) 1, HasDerivWithinAt (f 0) (f 1 θ) (Icc 0 1) θ :=
    fun θ hθ => hd 0 (by omega) θ hθ
  have hseg := cr_segment_bound (f 0) (f 1) (Y + (r:ℝ) * X) hd0 hlev 1
    ⟨zero_le_one, le_rfl⟩
  have h1 : (Y + (r:ℝ) * X) * 1 = Y + (r:ℝ) * X := mul_one _
  push_cast
  nlinarith [hseg, h1, mul_nonneg (Nat.cast_nonneg r) hX, hX]

public theorem CRMean : Parisi.CRMeanStatement := by
  intro f q X Y hq1 hX hY hd hX' hq
  exact cr_mean_aux f q X Y hq1 hX hY hd hX' hq

end Parisi.ComparisonRecursion.Proofs
