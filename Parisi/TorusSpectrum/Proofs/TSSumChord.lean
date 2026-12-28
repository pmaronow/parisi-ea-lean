module
public import Parisi.TorusSpectrum.Statements.Rank
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

namespace Parisi.TorusSpectrum.Proofs

private lemma sumChord_bound (L : Parisi.Side) (h : ℝ)
    (hchord : Parisi.TSChordStatement)
    (hcoord : Parisi.TSCoordinateStatement)
    (hmean : Parisi.TSMeanZeroStatement) :
    ∑ a : ZMod L.val, Real.exp (h * (ZMod.stdAddChar a).re) ≤
      L.val * Real.exp (h ^ 2 / 2) := by
  have hm : ∑ a : ZMod L.val, (ZMod.stdAddChar a).re = 0 := hmean L
  have hsum :
      ∑ a : ZMod L.val, Real.exp (h * (ZMod.stdAddChar a).re) ≤
        ∑ a : ZMod L.val, (Real.cosh h +
          (ZMod.stdAddChar a).re * ((Real.exp h - Real.exp (-h)) / 2)) :=
    Finset.sum_le_sum fun a _ => hchord h _ (hcoord L a)
  have hlin :
      ∑ a : ZMod L.val, (Real.cosh h +
          (ZMod.stdAddChar a).re * ((Real.exp h - Real.exp (-h)) / 2)) =
        (Fintype.card (ZMod L.val) : ℝ) * Real.cosh h +
          (∑ a : ZMod L.val, (ZMod.stdAddChar a).re) * ((Real.exp h - Real.exp (-h)) / 2) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ]
  rw [hlin, hm, zero_mul, add_zero, ZMod.card] at hsum
  exact le_trans hsum
    (mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq h) (Nat.cast_nonneg _))

public theorem TSSumChord : Parisi.TSSumChordStatement := by
  intro hchord hcoord hmean L h
  exact sumChord_bound L h hchord hcoord hmean

end Parisi.TorusSpectrum.Proofs
