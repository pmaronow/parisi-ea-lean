module
public import Parisi.ScheduleBounds.Statements.Schedule

namespace Parisi.ScheduleBounds.Proofs

private lemma sb_rpow_twentieth_one_le (x : ℝ) (hx : 1 ≤ x) :
    (1 : ℝ) ≤ Real.rpow x (1/20 : ℝ) :=
  Real.one_le_rpow hx (by norm_num)

private lemma sb_ceil_lt_succ (x : ℝ) (hx : 0 ≤ x) :
    ((⌈x⌉₊ : ℕ) : ℝ) < x + 1 :=
  Nat.ceil_lt_add_one hx

private lemma sb_rounds_lt (a y : ℝ) (ha : 0 < a) (hy : 1 ≤ y) :
    ((⌈(a+1) * y⌉₊ : ℕ) : ℝ) < (a+1) * y + 1 := by
  apply sb_ceil_lt_succ
  exact mul_nonneg (by linarith) (by linarith)

public theorem sbOrderUpper : Parisi.sbOrderUpperStatement := by
  unfold Parisi.sbOrderUpperStatement
  intro a d ha hlog
  have hy : (1 : ℝ) ≤ Real.rpow (Real.log d.val) (1/20 : ℝ) :=
    sb_rpow_twentieth_one_le _ hlog
  have hr : ((Parisi.Spatial.rounds a d : ℕ) : ℝ) <
      (a+1) * Real.rpow (Real.log d.val) (1/20 : ℝ) + 1 :=
    sb_rounds_lt a _ ha hy
  unfold Parisi.Spatial.order
  push_cast
  nlinarith [hr, hy]

end Parisi.ScheduleBounds.Proofs
