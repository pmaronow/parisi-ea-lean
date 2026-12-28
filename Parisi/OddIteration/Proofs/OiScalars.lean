module
public import Parisi.OddIteration.Statements.Control
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Parisi.OddIteration.Proofs

open Filter Topology

private lemma eventually_real_bound :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 1 ≤ Real.log x ∧ 2 * Real.log x ^ 3 ≤ x ^ ((1:ℝ)/8) := by
  have hx1 : ∀ᶠ x : ℝ in atTop, 1 ≤ x := eventually_ge_atTop 1
  have hlog : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop 1
  have hO : (fun x : ℝ => Real.log x ^ (3:ℝ)) =o[atTop] (fun x : ℝ => x ^ ((1:ℝ)/8)) :=
    isLittleO_log_rpow_rpow_atTop 3 (by norm_num)
  have hB : ∀ᶠ x : ℝ in atTop,
      ‖Real.log x ^ (3:ℝ)‖ ≤ (1/2:ℝ) * ‖x ^ ((1:ℝ)/8)‖ :=
    hO.bound (by norm_num)
  filter_upwards [hx1, hlog, hB] with x h0 h1 h2
  have hx0 : 0 < x := by linarith
  have hl0 : 0 ≤ Real.log x := by linarith
  have hn1 : ‖Real.log x ^ (3:ℝ)‖ = Real.log x ^ 3 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl0 _),
      show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hn2 : ‖x ^ ((1:ℝ)/8)‖ = x ^ ((1:ℝ)/8) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
  rw [hn1, hn2] at h2
  exact ⟨h0, h1, by linarith⟩

private lemma scalars_of_bound (x : ℝ) (hx : 1 ≤ x) (hlog : 1 ≤ Real.log x)
    (hb : 2 * Real.log x ^ 3 ≤ x ^ ((1:ℝ)/8)) :
    1 / x ≤ x ^ ((-1:ℝ)/2) ∧
    x ^ ((-1:ℝ)/2) ≤ x ^ ((-1:ℝ)/2) * Real.log x ^ 3 ∧
    2 * (x ^ ((-1:ℝ)/2) * Real.log x ^ 3) ≤ x ^ ((-3:ℝ)/8) ∧
    x ^ ((-3:ℝ)/8) ≤ 1 := by
  have hx0 : 0 < x := by linarith
  have hpos : 0 ≤ x ^ ((-1:ℝ)/2) := Real.rpow_nonneg hx0.le _
  have hsplit : x ^ ((-3:ℝ)/8) = x ^ ((-1:ℝ)/2) * x ^ ((1:ℝ)/8) := by
    rw [← Real.rpow_add hx0]
    congr 1
    norm_num
  have hcube : 1 ≤ Real.log x ^ 3 := one_le_pow₀ hlog
  have hinv : 1 / x = x ^ (-1:ℝ) := by
    rw [Real.rpow_neg_one, one_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hinv]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  · exact le_mul_of_one_le_right hpos hcube
  · rw [hsplit]
    have hm := mul_le_mul_of_nonneg_left hb hpos
    calc 2 * (x ^ ((-1:ℝ)/2) * Real.log x ^ 3)
        = x ^ ((-1:ℝ)/2) * (2 * Real.log x ^ 3) := by ring
      _ ≤ x ^ ((-1:ℝ)/2) * x ^ ((1:ℝ)/8) := hm
  · calc x ^ ((-3:ℝ)/8) ≤ x ^ (0:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = 1 := Real.rpow_zero x

public theorem OiScalars : Parisi.oiScalarsStatement := by
  have hT : Tendsto (fun d : Parisi.Dim => ((d.val : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  filter_upwards [hT.eventually eventually_real_bound] with d hd
  obtain ⟨h0, h1, h2⟩ := hd
  unfold Parisi.oiScalars Parisi.Spatial.eta
  exact scalars_of_bound _ h0 h1 h2

end Parisi.OddIteration.Proofs
