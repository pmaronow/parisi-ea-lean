module
public import Parisi.ScheduleBounds.Statements.Iteration
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Linarith

public section
namespace Parisi

theorem sbGeometric : sbGeometricStatement := by
  intro r p hr hr'
  have h : r < 1 := by linarith
  have hs := geom_sum_Ico_le_of_lt_one (m := 0) (n := p) hr h
  rw [Nat.Ico_zero_eq_range, pow_zero] at hs
  exact hs.trans ((div_le_iff₀ (sub_pos.mpr h)).mpr (by linarith))

theorem sbIteration_of_unroll (unroll : sbUnrollStatement) (geom : sbGeometricStatement) :
    sbIterationStatement := by
  intro K r p f hK hr hhalf hterminal hstep
  refine (unroll K r p f hr hstep p le_rfl).trans ?_
  have hs := mul_le_mul_of_nonneg_left (geom r p hr hhalf) hK
  have ht := mul_le_mul_of_nonneg_left hterminal (pow_nonneg hr p)
  rw [mul_comm 2 K, mul_comm 2 (r^p)]
  exact add_le_add hs ht

theorem sbTerminalPower_of_exponent (exponent : sbTerminalExponentStatement) :
    sbTerminalPowerStatement := by
  intro t D p m ht hD hm
  change (t ^ (-1 + D/m))^p ≤ t ^ (D-p)
  rw [← Real.rpow_mul_natCast (zero_le_one.trans ht)]
  exact Real.rpow_le_rpow_of_exponent_le ht ((exponent D p m hD hm).trans (by linarith))

theorem sbRemainder_of_terminal (terminal : sbTerminalPowerStatement)
    (absorb : sbErrorAbsorbStatement) : sbRemainderStatement := by
  intro t D p m ht hD hm
  have ht' : 1 ≤ t := by linarith
  have hterm := terminal t D p m ht' hD hm
  have hbase : Real.rpow t (D - (m:ℝ)/2) ≤ Real.rpow t (D-p) := by
    apply Real.rpow_le_rpow_of_exponent_le ht'
    rw [hm]
    push_cast
    linarith
  have hsum := absorb t (D-p) ht
  rw [show D - (p : ℝ) + 2 = D + 2 - p by linarith] at hsum
  linarith only [hterm, hbase, hsum]

end Parisi
