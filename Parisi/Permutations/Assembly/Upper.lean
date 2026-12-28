module
public import Parisi.Permutations.Statements.Upper
import Mathlib.Tactic.NormNum

public section
namespace Parisi
open Local

theorem permSKValid : PermSKValidStatement := by
  intro V _ _
  refine ⟨fun i j => ?_, fun i j => ?_, fun i => ?_⟩
  · simp only [skK, eq_comm]
  · unfold skK
    split
    · exact le_rfl
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · simp [skK]

theorem permExcess_of_rows (hv : PermAverageValidStatement)
    (he : PermAverageEntryStatement) (hq : PermPairFactsStatement)
    (hr : PermSKRowStatement) (ha : PermCorrectionStatement) : PermExcessStatement := by
  intro p V _ _ K hN hK
  have hn : (1 : ℝ) < Fintype.card V := by
    exact_mod_cast (show 1 < Fintype.card V from hN)
  have hrow := hr V (permAverage K) (pairQ p (skK V)) _ (hv V K hK)
    (he V K hN hK) (hq p V (skK V)).2.2.2
  rw [← ha _ _ hn]
  unfold mean at hrow ⊢
  refine (div_le_iff₀ (zero_lt_one.trans hn)).mpr ?_
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hrow i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem permPressureStep_of_support (hs : PermSupportStatement)
    (hr : PermOrderedRateStatement) : PermPressureStepStatement := by
  intro hc p V _ _ _ K L hK hL
  have h := hs hc p V K L hK hL
  rw [hr p V K L hK hL] at h
  have hdiv := div_le_div_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  rw [sub_div, mul_div_assoc] at hdiv
  exact sub_le_iff_le_add'.mp hdiv

theorem permPressureComparison_of_average (havg : PermFreeAverageStatement)
    (hv : PermAverageValidStatement) (hsk : PermSKValidStatement)
    (hstep : PermPressureStepStatement) (he : PermExcessStatement) :
    PermPressureComparisonStatement := by
  intro hc p V _ _ K hN hK
  let _ : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le (Nat.zero_lt_succ 1) hN)
  have h1 : pressure p K ≤ pressure p (permAverage K) :=
    div_le_div_of_nonneg_right (havg hc p V K hK) (Nat.cast_nonneg _)
  refine h1.trans ((hstep hc p V (skK V) (permAverage K) (hsk V) (hv V K hK)).trans ?_)
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (he p V K hN hK) (div_nonneg p.ht.le (by norm_num)))

theorem permSKUpper_of_minimum : PermSKUpperStatement := by
  intro hg hm p V _ _ _
  have hmin : ∃ ν, Minimizes p ν := ⟨parisiMeasure p, (hm.1 p).1⟩
  obtain ⟨ν, hν⟩ := hmin
  have h := hg p V ν
  rw [(hm.1 p).2 ν hν] at h
  exact h

theorem permPressureUpper_of_comparison (hc : PermPressureComparisonStatement)
    (hsk : PermSKUpperStatement) : PermPressureUpperStatement := by
  intro hconc hg hm p V _ _ K hN hK
  let _ : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le (Nat.zero_lt_succ 1) hN)
  exact (hc hconc p V K hN hK).trans (add_le_add (hsk hg hm p V) le_rfl)

end Parisi
