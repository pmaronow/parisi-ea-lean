module
public import Parisi.RetentionIdentity.Statements.Bounds

namespace Parisi.RetentionIdentity.Proofs

open Parisi Parisi.Local

private theorem riMean_const {V : Type} [Fintype V] [Nonempty V] (c : ℝ) :
    Parisi.mean (fun _ : V => c) = c := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [Parisi.mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

private theorem riMean_mono {V : Type} [Fintype V] [Nonempty V] (f g : V → ℝ)
    (h : ∀ i, f i ≤ g i) : Parisi.mean f ≤ Parisi.mean g := by
  unfold Parisi.mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

private theorem riMean_affine {V : Type} [Fintype V] [Nonempty V] (c t : ℝ) (r : V → ℝ) :
    Parisi.mean (fun i => c + t * r i / 2) = c + t * Parisi.mean r / 2 := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [Parisi.mean, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

public theorem riBarBoundsStep : Parisi.riBarBoundsStepStatement := by
  intro hSite hMean p V _ _ _ K hK
  have hEq := (hMean p V K hK).2
  have hs := fun i => hSite p V K hK i
  rw [hEq]
  constructor
  · calc riC p = Parisi.mean (fun _ : V => riC p) := (riMean_const _).symm
      _ ≤ _ := riMean_mono _ _ fun i => (hs i).1
  · calc _ ≤ Parisi.mean (fun i => riC p + p.t * row K i / 2) :=
          riMean_mono _ _ fun i => (hs i).2
      _ = riC p + p.t * Parisi.mean (row K) / 2 := riMean_affine _ _ _

end Parisi.RetentionIdentity.Proofs
