module
public import Parisi.ComparisonRecursion.Statements.Scale

namespace Parisi.ComparisonRecursion.Proofs

open Filter Parisi.Spatial

private lemma tendsto_dim_real : Tendsto (fun d : Parisi.Dim => (d.val : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop

private lemma eventually_log_ge (C : ℝ) :
    ∀ᶠ d : Parisi.Dim in atTop, C ≤ Real.log (d.val : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_dim_real).eventually_ge_atTop C

private lemma eventually_sixth_log_le :
    ∀ᶠ d : Parisi.Dim in atTop, (Real.log (d.val : ℝ)) ^ 6 ≤ (d.val : ℝ) := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 6)).bound (by norm_num : (0:ℝ) < 1)
  filter_upwards [tendsto_dim_real.eventually h] with d hd
  have h6 : 0 ≤ (Real.log (d.val : ℝ)) ^ 6 := by positivity
  have hx : 0 ≤ (d.val : ℝ) := by positivity
  have hd' := hd
  simp only [Real.norm_eq_abs, id_eq, one_mul] at hd'
  rwa [abs_of_nonneg h6, abs_of_nonneg hx] at hd'

private lemma one_le_dim_real (d : Parisi.Dim) : (1 : ℝ) ≤ (d.val : ℝ) := by
  have h : 1 ≤ d.val := d.pos
  exact_mod_cast h

private lemma eta_eq (d : Parisi.Dim) :
    eta d = (Real.sqrt (d.val : ℝ))⁻¹ * (Real.log (d.val : ℝ)) ^ 3 := by
  have hx : 0 ≤ (d.val : ℝ) := by linarith [one_le_dim_real d]
  have hpow : Real.rpow (d.val : ℝ) (-(1 / 2)) = (Real.sqrt (d.val : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_neg hx _
  unfold eta
  rw [show ((-1 : ℝ) / 2) = -(1 / 2) by norm_num, hpow]

private lemma eta_nonneg (d : Parisi.Dim) : 0 ≤ eta d := by
  rw [eta_eq]
  exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (pow_nonneg (Real.log_nonneg (one_le_dim_real d)) 3)

private lemma eta_le_one (d : Parisi.Dim) (h : (Real.log (d.val : ℝ)) ^ 6 ≤ (d.val : ℝ)) :
    eta d ≤ 1 := by
  have hpos : 0 < Real.sqrt (d.val : ℝ) :=
    Real.sqrt_pos.mpr (by linarith [one_le_dim_real d])
  rw [eta_eq, inv_mul_le_iff₀ hpos, mul_one]
  have h2 : ((Real.log (d.val : ℝ)) ^ 3) ^ 2 ≤ (d.val : ℝ) := by
    rw [show ((Real.log (d.val : ℝ)) ^ 3) ^ 2 = (Real.log (d.val : ℝ)) ^ 6 by ring]
    exact h
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h2)

private lemma sixth_le_of_twentieth (a M L : ℝ) (ha : 0 < a) (hM : 1 ≤ M)
    (hLa : a ^ 6 ≤ L) (h : M ^ 20 ≤ a * L) : M ^ 6 ≤ L := by
  rcases le_total M a with hMa | hMa
  · calc M ^ 6 ≤ a ^ 6 := pow_le_pow_left₀ (by linarith) hMa 6
      _ ≤ L := hLa
  · have h1 : a * M ^ 6 ≤ M ^ 20 := by
      calc a * M ^ 6 ≤ M * M ^ 6 := mul_le_mul_of_nonneg_right hMa (by positivity)
        _ = M ^ 7 := by ring
        _ ≤ M ^ 20 := pow_le_pow_right₀ hM (by norm_num)
    exact le_of_mul_le_mul_left (h1.trans h) ha

public theorem CRThreshold : Parisi.CRThresholdStatement := by
  intro A
  have hA : (0 : ℝ) < (A : ℝ) + 1 := by positivity
  filter_upwards [eventually_sixth_log_le, eventually_log_ge (((A : ℝ) + 1) ^ 6)]
    with d h6 hL
  refine ⟨⟨eta_nonneg d, eta_le_one d h6⟩, ?_⟩
  intro m hm hbig
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  exact sixth_le_of_twentieth ((A : ℝ) + 1) (m : ℝ) (Real.log (d.val : ℝ)) hA hm1 hL hbig

end Parisi.ComparisonRecursion.Proofs
