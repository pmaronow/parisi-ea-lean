module
public import Parisi.Support.Statements.Harmonic

public section
open Filter
namespace Parisi

theorem supportHarmonicLimit : SupportHarmonicLimitStatement := by
  intro c hc hb
  by_contra h
  have hp := lt_of_le_of_ne hc (Ne.symm h)
  obtain ⟨M, hM⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (1 / c))).exists
  exact (not_lt_of_ge (hb M)) ((div_lt_iff₀' hp).mp hM)

theorem supportScalarZero_of_harmonic (hstep : SupportHarmonicStepStatement)
    (ht : SupportTelescopeStatement) (hl : SupportHarmonicLimitStatement) :
    SupportScalarZeroStatement := by
  intro a p α hp hα hb hr
  have h := ht a (p * α / 3) (hb 1).2 (fun n => hα.trans (hb n).1)
    (fun i => hstep i p α _ _ hp hα (hb (i + 1)).1 (hr (i + 1) (Nat.succ_pos i)))
  have he := hl _ (div_nonneg (mul_nonneg hp.le hα) (by norm_num)) h
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right (by norm_num))).resolve_left hp.ne'

end Parisi
