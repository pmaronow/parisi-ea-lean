module
public import Parisi.ComparisonRecursion.Statements.Positive

namespace Parisi.ComparisonRecursion.Proofs

open Parisi Parisi.Spatial

private lemma expC_le_budget {d : Dim} {K C : ℝ} {m : ℕ} (hCK : C ≤ K)
    (hnum : Real.exp (K * (m:ℝ)^5) ≤ budget d K m) :
    Real.exp (C * (m:ℝ)^5) ≤ budget d K m := by
  refine le_trans (Real.exp_le_exp.mpr ?_) hnum
  exact mul_le_mul_of_nonneg_right hCK (by positivity)

private lemma rpow_half_le_crH {d : Dim} {K : ℝ} {m : ℕ} (hK : 1 ≤ K) :
    Real.rpow d.val (-(m:ℝ)/2) ≤ crH d K m := by
  have hd1 : (1:ℝ) ≤ (d.val:ℝ) := by
    have h := d.pos
    exact_mod_cast h
  unfold crH
  exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)

private lemma one_add_radius_le {R : ℕ} {r : ℕ} (hr : r ≤ R + 1) :
    (1 + (r:ℝ)) ≤ 2 + (R:ℝ) := by
  have : (r:ℝ) ≤ (R:ℝ) + 1 := by exact_mod_cast hr
  linarith

public theorem CRMoment : Parisi.CRMomentStatement := by
  intro p d L c A K hD m n v R hN i
  obtain ⟨C, hCK, hmom⟩ := hD.mom
  obtain ⟨hrow, hh⟩ := hmom m hN.range i
  have hE : Real.exp (C * (m:ℝ)^5) ≤ budget d K m := expC_le_budget hCK hN.moment
  have hB : 0 ≤ budget d K m := le_trans (by norm_num) hN.base
  have hD0 : 0 ≤ Real.rpow d.val (-(m:ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  constructor
  · calc hMoment p d L i m
        ≤ Real.exp (C * (m:ℝ)^5) * Real.rpow d.val (-(m:ℝ)/2) := hh
      _ ≤ budget d K m * Real.rpow d.val (-(m:ℝ)/2) :=
          mul_le_mul_of_nonneg_right hE (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ budget d K m * crH d K m :=
          mul_le_mul_of_nonneg_left (rpow_half_le_crH hD.kpos) hB
  · intro s hs hr
    have hr' : (1 + (radius s:ℝ)) ≤ 2 + (R:ℝ) := one_add_radius_le hr
    have hP : (1 + (radius s:ℝ))^(2*m) ≤ budget d K m :=
      le_trans (pow_le_pow_left₀ (by positivity) hr' _) hN.radiusCost
    calc rowMoment p i m s
        ≤ Real.exp (C * (m:ℝ)^5) * (1 + (radius s:ℝ))^(2*m) * Real.rpow d.val (-(m:ℝ)) :=
          hrow s hs
      _ ≤ budget d K m * budget d K m * Real.rpow d.val (-(m:ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hE hP (by positivity) hB) hD0
      _ = budget d K m ^ 2 * Real.rpow d.val (-(m:ℝ)) := by ring

end Parisi.ComparisonRecursion.Proofs
