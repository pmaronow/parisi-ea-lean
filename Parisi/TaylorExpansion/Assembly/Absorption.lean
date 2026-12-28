module
public import Parisi.TaylorExpansion.Statements.Absorption

public section
namespace Parisi

theorem tayAbsorption_of_logs (cost : TayLogPriceStatement) (grow : TayLogRegimeStatement) :
    TayAbsorptionStatement := by
  intro C A d m b n hC hA hd hm hn hd' hb hn'
  rcases Nat.eq_zero_or_pos b with h | h
  · rw [h, Nat.cast_zero, zero_mul]
    exact Real.rpow_nonneg hd.le _
  have hx : 0 < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 4) hm)
  have hy : 0 < ((n+m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.add_pos_left hn _)
  have hz : 0 < (b:ℝ) * (C * (n+m : ℕ))^(4*m) :=
    mul_pos (Nat.cast_pos.mpr h) (pow_pos (mul_pos (lt_of_lt_of_le zero_lt_one hC) hy) _)
  refine le_trans ((Real.log_le_iff_le_exp hz).mp ?_) (Real.rpow_def_of_pos hd (A^2 * (1+8*C) / m)).symm.le
  exact (cost C A m b n hC hA hm h hn hb hn').trans (grow C A m (Real.log d) hC hA hx hd')

end Parisi
