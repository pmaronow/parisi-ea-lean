module
public import Parisi.PinnedPairing.Statements.Costs

namespace Parisi.PinnedPairing.Proofs

open Filter

private theorem log_two_le_one_aux : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  linarith

private theorem poly_aux (l m : ℝ) (hl : 4 ≤ l) (hml : m ≤ l) :
    Real.log 2 + 2 * m * l ≤ l ^ 6 / 2 := by
  have h2 : 16 ≤ l ^ 2 := by nlinarith
  have h4 : 256 ≤ l ^ 4 := by
    have e : l ^ 4 = (l ^ 2) ^ 2 := by ring
    rw [e]
    nlinarith
  have h6 : 256 * l ^ 2 ≤ l ^ 6 := by
    have e : l ^ 6 = l ^ 2 * l ^ 4 := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg l)]
  have hml2 : m * l ≤ l ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hml (by linarith : (0:ℝ) ≤ l)]
  have hlog := log_two_le_one_aux
  linarith

private theorem rho_aux (l m R : ℝ) (hl : 4 ≤ l) (hml : m ≤ l)
    (hR : R ≤ 2 * Real.exp (-(l) ^ 6 / 2)) :
    R ≤ Real.exp (l * -m) ^ 2 := by
  have hp := poly_aux l m hl hml
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hle : Real.exp (Real.log 2 + -(l) ^ 6 / 2) ≤ Real.exp (-(2 * m * l)) :=
    Real.exp_le_exp.2 (by linarith)
  have heq : Real.exp (-(2 * m * l)) = Real.exp (l * -m) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  calc R ≤ 2 * Real.exp (-(l) ^ 6 / 2) := hR
    _ = Real.exp (Real.log 2 + -(l) ^ 6 / 2) := by rw [Real.exp_add, h2]
    _ ≤ Real.exp (-(2 * m * l)) := hle
    _ = Real.exp (l * -m) ^ 2 := heq

public theorem ppRank : Parisi.ppRankStatement := by
  unfold Parisi.ppRankStatement
  have hlog : ∀ᶠ d : Parisi.Dim in atTop, (4:ℝ) ≤ Real.log ((d.val : ℕ) : ℝ) := by
    have h : Tendsto (fun d : Parisi.Dim => Real.log ((d.val : ℕ) : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)
    exact h.eventually_ge_atTop 4
  filter_upwards [hlog] with d hd
  intro L m hS hm
  have hm' := hm
  unfold Parisi.Spatial.momentRange at hm'
  obtain ⟨_, hm_le⟩ := hm'
  have hdpos : (0:ℝ) < ((d.val : ℕ) : ℝ) := Nat.cast_pos.mpr d.pos
  have hrho : Parisi.Spatial.rho d L ≤
      2 * Real.exp (-(Real.log ((d.val : ℕ) : ℝ)) ^ 6 / 2) :=
    hS.2.2.2.2.2.2.2.2.2.2.2
  have hr1 : Real.rpow (Real.log ((d.val : ℕ) : ℝ)) (1/6 : ℝ) ≤
      Real.log ((d.val : ℕ) : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ Real.log ((d.val : ℕ) : ℝ) by linarith)
      (show (1/6 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h
  have hml : (m : ℝ) ≤ Real.log ((d.val : ℕ) : ℝ) := le_trans hm_le hr1
  have hfl : Parisi.ppFloor d m = Real.exp (Real.log ((d.val : ℕ) : ℝ) * -(m : ℝ)) := by
    unfold Parisi.ppFloor
    exact Real.rpow_def_of_pos hdpos _
  rw [hfl]
  have hkey := rho_aux (Real.log ((d.val : ℕ) : ℝ)) (m : ℝ) (Parisi.Spatial.rho d L)
    hd hml hrho
  calc Real.sqrt (Parisi.Spatial.rho d L)
      ≤ Real.sqrt (Real.exp (Real.log ((d.val : ℕ) : ℝ) * -(m : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt hkey
    _ = Real.exp (Real.log ((d.val : ℕ) : ℝ) * -(m : ℝ)) :=
        Real.sqrt_sq (Real.exp_pos _).le

end Parisi.PinnedPairing.Proofs
