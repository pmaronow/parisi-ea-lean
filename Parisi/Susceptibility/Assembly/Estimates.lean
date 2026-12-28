module
public import Parisi.Susceptibility.Statements.Estimates

@[expose] public section
namespace Parisi

theorem chiScaledMass_of_count (hcount : chiScaledCountStatement) : chiScaledMassStatement := by
  intro n r k s c hs hr hk hc hbig
  calc
    s^n ≤ s^n * ((2 : ℝ)^n * c) := le_mul_of_one_le_right (pow_nonneg hs n) hbig
    _ = s^n * (2 : ℝ)^n * c := (mul_assoc _ _ _).symm
    _ ≤ (k : ℝ) * c := mul_le_mul_of_nonneg_right (hcount n r k s hs hr hk) hc

theorem chiSeriesFloor_of_finite (hfinite : chiFiniteFloorStatement) : chiSeriesFloorStatement := by
  intro V S f c hc hf
  exact (hfinite V S f c hc hf).trans (ENNReal.sum_le_tsum S)

theorem chiMean_of_center_exception (hcenter : chiCenterStatement)
    (hexception : chiExceptionStatement) : chiMeanStatement := by
  intro V inst o f N w ε B hcard hN hε hB ho hrest
  rw [hcenter V f N w hcard hN, div_le_iff₀ hN]
  have hsum := hexception V o (fun z => f z - w) (ε/2) B (half_pos hε).le ho hrest
  rw [hcard] at hsum
  refine hsum.trans ((add_le_add hB le_rfl).trans ?_)
  rw [← mul_add, add_halves, mul_comm]

end Parisi
