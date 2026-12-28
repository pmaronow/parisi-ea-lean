module
public import Parisi.SwapRemainder.Statements.Split

namespace Parisi.SwapRemainder.Proofs

private lemma sra_jensen_sqrt {X : Type} [Fintype X] [Nonempty X] (b : X → ℝ)
    (hb : ∀ y, 0 ≤ b y) :
    (∑ y, Real.sqrt (b y)) / (Fintype.card X : ℝ) ≤
      Real.sqrt ((∑ y, b y) / (Fintype.card X : ℝ)) := by
  have hN : (0 : ℝ) < (Fintype.card X : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have h1 : ((∑ y, Real.sqrt (b y)) / (Fintype.card X : ℝ)) ^ 2 ≤
      (∑ y, Real.sqrt (b y) ^ 2) / (Fintype.card X : ℝ) := by
    have := sum_div_card_sq_le_sum_sq_div_card (s := (Finset.univ : Finset X))
      (f := fun y => Real.sqrt (b y))
    simpa only [Finset.card_univ] using this
  have h2 : ∑ y, Real.sqrt (b y) ^ 2 = ∑ y, b y :=
    Finset.sum_congr rfl (fun y _ => Real.sq_sqrt (hb y))
  rw [h2] at h1
  have hS : 0 ≤ (∑ y, Real.sqrt (b y)) / (Fintype.card X : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun y _ => Real.sqrt_nonneg _) hN.le
  have hM : 0 ≤ (∑ y, b y) / (Fintype.card X : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun y _ => hb y) hN.le
  exact (Real.le_sqrt hS hM).mpr h1

public theorem SRAverage : Parisi.SRAverageStatement := by
  intro X _ _ a b c e D R h hD hR hh hb hc he ha
  dsimp only
  have hN : (0 : ℝ) < (Fintype.card X : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hD' : 0 ≤ D * R * h := mul_nonneg (mul_nonneg hD (by linarith)) hh
  have hSe : 0 ≤ (∑ y, e y) / (Fintype.card X : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun y _ => he y) hN.le

  have hsum : ∑ y, |a y| ≤ ∑ y, D * (R * h * (Real.sqrt (b y) + Real.sqrt (c y)) + e y) :=
    Finset.sum_le_sum fun y _ => ha y
  have hexp : ∑ y, D * (R * h * (Real.sqrt (b y) + Real.sqrt (c y)) + e y) =
      D * R * h * (∑ y, Real.sqrt (b y)) + D * R * h * (∑ y, Real.sqrt (c y))
        + D * (∑ y, e y) := by
    have key : ∀ y, D * (R * h * (Real.sqrt (b y) + Real.sqrt (c y)) + e y) =
        D * R * h * Real.sqrt (b y) + D * R * h * Real.sqrt (c y) + D * e y :=
      fun y => by ring
    rw [Finset.sum_congr rfl (fun y _ => key y)]
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hnum : |∑ y, a y| ≤
      D * R * h * (∑ y, Real.sqrt (b y)) + D * R * h * (∑ y, Real.sqrt (c y))
        + D * (∑ y, e y) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (hsum.trans hexp.le)
  rw [abs_div, abs_of_pos hN]
  have hdiv : |∑ y, a y| / (Fintype.card X : ℝ) ≤
      (D * R * h * (∑ y, Real.sqrt (b y)) + D * R * h * (∑ y, Real.sqrt (c y))
        + D * (∑ y, e y)) / (Fintype.card X : ℝ) := by
    gcongr
  have hsplit : (D * R * h * (∑ y, Real.sqrt (b y)) + D * R * h * (∑ y, Real.sqrt (c y))
        + D * (∑ y, e y)) / (Fintype.card X : ℝ) =
      D * R * h * ((∑ y, Real.sqrt (b y)) / (Fintype.card X : ℝ))
        + D * R * h * ((∑ y, Real.sqrt (c y)) / (Fintype.card X : ℝ))
        + D * ((∑ y, e y) / (Fintype.card X : ℝ)) := by
    ring

  have hJb := sra_jensen_sqrt b hb
  have hJc := sra_jensen_sqrt c hc
  have hbound : D * R * h * ((∑ y, Real.sqrt (b y)) / (Fintype.card X : ℝ))
      + D * R * h * ((∑ y, Real.sqrt (c y)) / (Fintype.card X : ℝ))
      ≤ D * R * h * Real.sqrt ((∑ y, b y) / (Fintype.card X : ℝ))
      + D * R * h * Real.sqrt ((∑ y, c y) / (Fintype.card X : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hJb hD'
    have h2 := mul_le_mul_of_nonneg_left hJc hD'
    linarith

  have hE : D * ((∑ y, e y) / (Fintype.card X : ℝ)) ≤
      D * R * ((∑ y, e y) / (Fintype.card X : ℝ)) := by
    have hid : D * R * ((∑ y, e y) / (Fintype.card X : ℝ)) -
        D * ((∑ y, e y) / (Fintype.card X : ℝ)) =
        D * (R - 1) * ((∑ y, e y) / (Fintype.card X : ℝ)) := by ring
    have hnn : 0 ≤ D * (R - 1) * ((∑ y, e y) / (Fintype.card X : ℝ)) :=
      mul_nonneg (mul_nonneg hD (by linarith)) hSe
    linarith
  have hfin : D * R * (h * (Real.sqrt ((∑ y, b y) / (Fintype.card X : ℝ))
      + Real.sqrt ((∑ y, c y) / (Fintype.card X : ℝ)))
      + (∑ y, e y) / (Fintype.card X : ℝ)) =
      D * R * h * Real.sqrt ((∑ y, b y) / (Fintype.card X : ℝ))
      + D * R * h * Real.sqrt ((∑ y, c y) / (Fintype.card X : ℝ))
      + D * R * ((∑ y, e y) / (Fintype.card X : ℝ)) := by
    ring
  rw [hfin]
  linarith [hdiv, hsplit, hbound, hE]

end Parisi.SwapRemainder.Proofs
