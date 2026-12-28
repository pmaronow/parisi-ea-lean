module
public import Parisi.Sensitivity.Statements.Path

namespace Parisi.Sensitivity.Proofs

private lemma sqrt_scale_identity (N γ D : ℝ) (hN : 0 < N) (hγ : 0 < γ) (hD : 0 ≤ D) :
    Real.sqrt (γ * N) * Real.sqrt D = Real.sqrt (γ * D / N) * N := by
  have hN' : N ≠ 0 := hN.ne'
  have hγN : 0 ≤ γ * N := mul_nonneg hγ.le hN.le
  have hq : 0 ≤ γ * D / N := div_nonneg (mul_nonneg hγ.le hD) hN.le
  have hrad : γ * N * D = (γ * D / N) * N ^ 2 := by
    field_simp
  have h1 : Real.sqrt (γ * N) * Real.sqrt D = Real.sqrt (γ * N * D) :=
    (Real.sqrt_mul hγN D).symm
  have h2 : Real.sqrt (γ * N * D) = Real.sqrt (γ * D / N) * N := by
    rw [hrad, Real.sqrt_mul hq, Real.sqrt_sq hN.le]
  rw [h1, h2]

private lemma abs_scale_bound (N γ D X Y : ℝ) (hN : 0 < N) (hγ : 0 < γ) (hD : 0 ≤ D)
    (h : |Y - X| ≤ 2 * Real.sqrt (γ * N) * Real.sqrt D) :
    |Y - X| / N ≤ 2 * Real.sqrt (γ * D / N) := by
  have hfin : 2 * Real.sqrt (γ * N) * Real.sqrt D = 2 * Real.sqrt (γ * D / N) * N := by
    linear_combination 2 * sqrt_scale_identity N γ D hN hγ hD
  rw [div_le_iff₀ hN]
  exact h.trans hfin.le

public theorem SensFieldScale : Parisi.SensFieldScaleStatement := by
  intro N γ D X Y hN hγ hD h
  have e1 : Y / N - X / N = (Y - X) / N := by
    rw [sub_div]
  rw [e1, abs_div, abs_of_pos hN]
  exact abs_scale_bound N γ D X Y hN hγ hD h

end Parisi.Sensitivity.Proofs
