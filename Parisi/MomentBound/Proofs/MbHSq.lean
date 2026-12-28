module
public import Parisi.MomentBound.Statements.Transfer

namespace Parisi.MomentBound.Proofs

open Parisi

private lemma mbHSq_key (t E R : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hE : 1 ≤ E)
    (hR : R ≤ E * t) :
    (t + Real.sqrt R) ^ 2 ≤ 4 * E * t := by
  have hs0 : 0 ≤ Real.sqrt R := Real.sqrt_nonneg R
  have hEt : 0 ≤ E * t := mul_nonneg (by linarith) ht0
  have hs2 : Real.sqrt R ^ 2 ≤ E * t := by
    rcases le_total 0 R with h | h
    · rw [Real.sq_sqrt h]
      exact hR
    · rw [Real.sqrt_eq_zero_of_nonpos h]
      simpa using hEt
  have ht2 : t ^ 2 ≤ E * t := by
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1), mul_nonneg (sub_nonneg.mpr hE) ht0]
  nlinarith [sq_nonneg (t - Real.sqrt R)]

private lemma mbHSq_cost_one (I : ℝ) (m : ℕ) (hI : 0 ≤ I) : 1 ≤ mbCost I m := by
  unfold mbCost
  apply Real.one_le_exp
  have h5 : (0:ℝ) ≤ (m:ℝ) ^ 5 := by positivity
  exact mul_nonneg hI h5

private lemma mbHSq_floor_bounds (d : Dim) (m : ℕ) :
    0 ≤ mbFloor d m ∧ mbFloor d m ≤ 1 := by
  constructor
  · unfold mbFloor
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · unfold mbFloor
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · have h1 : 0 < d.val := d.pos
      exact_mod_cast h1
    · have h0 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
      linarith

public theorem MbHSq : Parisi.MbHSqStatement := by
  unfold Parisi.MbHSqStatement
  intro p I d L i m hI _hm hM
  obtain ⟨ht0, ht1⟩ := mbHSq_floor_bounds d m
  have hE : 1 ≤ mbCost I m := mbHSq_cost_one I m hI
  have key := mbHSq_key (mbFloor d m) (mbCost I m) (mbM p d L i m) ht0 ht1 hE hM
  show (mbFloor d m + Real.sqrt (mbM p d L i m)) ^ 2 ≤ 4 * mbCost I m * mbFloor d m
  exact key

end Parisi.MomentBound.Proofs
