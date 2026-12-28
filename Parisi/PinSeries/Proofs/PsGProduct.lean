module
public import Parisi.PinSeries.Statements.Growth

namespace Parisi.PinSeries.Proofs

private theorem psg_split (r x y : ℝ) (a h e : ℕ) :
    r ^ a * (Real.exp x * r ^ h) * (Real.exp y / r ^ e)
      = Real.exp (x + y) * (r ^ (a + h) / r ^ e) := by
  rw [Real.exp_add, pow_add]
  ring

private theorem psg_pow_div_le (r : ℝ) (a h e : ℕ) (hr : 1 ≤ r) (he : a + h + 2 ≤ e) :
    r ^ (a + h) / r ^ e ≤ 1 / r ^ 2 := by
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have h1 : r ^ (a + h + 2) = r ^ (a + h) * r ^ 2 := pow_add r (a + h) 2
  have h2 : r ^ (a + h + 2) ≤ r ^ e := pow_le_pow_right₀ hr he
  rw [div_le_div_iff₀ (pow_pos hr0 e) (pow_pos hr0 2), one_mul]
  rw [h1] at h2
  exact h2

public theorem PsGProduct : Parisi.PsGProductStatement := by
  unfold Parisi.PsGProductStatement
  intro B F W x y r a h e hr he hB0 hBr hF0 hFr hW0 hWr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have hrpow : 0 ≤ r ^ a := pow_nonneg hr0.le a
  have hFr' : 0 ≤ Real.exp x * r ^ h :=
    mul_nonneg (Real.exp_pos x).le (pow_nonneg hr0.le h)
  refine ⟨mul_nonneg (mul_nonneg hB0 hF0) hW0, ?_⟩
  have h1 : B * F ≤ r ^ a * (Real.exp x * r ^ h) := mul_le_mul hBr hFr hF0 hrpow
  have h2 : B * F * W ≤ r ^ a * (Real.exp x * r ^ h) * (Real.exp y / r ^ e) :=
    mul_le_mul h1 hWr hW0 (mul_nonneg hrpow hFr')
  have h3 : Real.exp (x + y) * (r ^ (a + h) / r ^ e) ≤ Real.exp (x + y) * (1 / r ^ 2) :=
    mul_le_mul_of_nonneg_left (psg_pow_div_le r a h e hr he) (Real.exp_pos _).le
  rw [psg_split r x y a h e] at h2
  exact le_trans h2 h3

end Parisi.PinSeries.Proofs
