module
public import Parisi.SwapRemainder.Statements.Mask

namespace Parisi.SwapRemainder.Proofs

open Filter

private lemma key_bound (A : ℕ) (x : ℝ) (hx : 0 < x)
    (h1 : 8 * (A:ℝ) ≤ Real.rpow x (1/4:ℝ)) (h2 : 1 ≤ Real.log x) :
    0 ≤ Real.rpow x ((-1:ℝ)/2) * (Real.log x) ^ 3 ∧
      8 * (A:ℝ) * Real.rpow x (1/4:ℝ) / x ≤
        Real.rpow x ((-1:ℝ)/2) * (Real.log x) ^ 3 := by
  have hr0 : 0 ≤ Real.rpow x (1/4:ℝ) := Real.rpow_nonneg hx.le _
  have hsq : Real.rpow x (1/2:ℝ) = Real.rpow x (1/4:ℝ) * Real.rpow x (1/4:ℝ) := by
    have h : Real.rpow x ((1/4:ℝ) + 1/4) = Real.rpow x (1/4:ℝ) * Real.rpow x (1/4:ℝ) :=
      Real.rpow_add hx _ _
    have e : (1/4:ℝ) + 1/4 = 1/2 := by norm_num
    rw [e] at h
    exact h
  have hneg : Real.rpow x ((-1:ℝ)/2) = Real.rpow x (1/2:ℝ) / x := by
    have h : Real.rpow x ((1/2:ℝ) - 1) = Real.rpow x (1/2:ℝ) / x :=
      Real.rpow_sub_one hx.ne' _
    have e : (1/2:ℝ) - 1 = (-1:ℝ)/2 := by norm_num
    rw [e] at h
    exact h
  have hL0 : 0 ≤ Real.log x := by linarith
  have hL3 : 1 ≤ (Real.log x) ^ 3 := one_le_pow₀ h2
  have hpow : 0 ≤ Real.rpow x ((-1:ℝ)/2) := Real.rpow_nonneg hx.le _
  refine ⟨mul_nonneg hpow (pow_nonneg hL0 3), ?_⟩
  rw [hneg, hsq]
  have hkey : 8 * (A:ℝ) * Real.rpow x (1/4:ℝ) ≤
      Real.rpow x (1/4:ℝ) * Real.rpow x (1/4:ℝ) * (Real.log x) ^ 3 := by
    nlinarith [mul_nonneg hr0 hr0, mul_nonneg (sub_nonneg.2 h1) hr0,
      mul_nonneg (mul_nonneg hr0 hr0) (sub_nonneg.2 hL3)]
  calc 8 * (A:ℝ) * Real.rpow x (1/4:ℝ) / x
      ≤ Real.rpow x (1/4:ℝ) * Real.rpow x (1/4:ℝ) * (Real.log x) ^ 3 / x := by
        gcongr
    _ = Real.rpow x (1/4:ℝ) * Real.rpow x (1/4:ℝ) / x * (Real.log x) ^ 3 := by ring

public theorem SRMaskThreshold : Parisi.SRMaskThresholdStatement := by
  intro A hA
  have hdim : Tendsto (fun d : Parisi.Dim => ((d.val : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have h1 : ∀ᶠ d : Parisi.Dim in atTop, 8 * (A:ℝ) ≤ Real.rpow ((d.val : ℕ) : ℝ) (1/4:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hdim).eventually_ge_atTop _
  have h2 : ∀ᶠ d : Parisi.Dim in atTop, 1 ≤ Real.log ((d.val : ℕ) : ℝ) :=
    (Real.tendsto_log_atTop.comp hdim).eventually_ge_atTop _
  filter_upwards [h1, h2] with d hd1 hd2
  have hpos : (0:ℝ) < ((d.val : ℕ) : ℝ) := Nat.cast_pos.mpr d.pos
  unfold Parisi.Spatial.eta
  exact key_bound A _ hpos hd1 hd2

end Parisi.SwapRemainder.Proofs
