module
public import Parisi.PinSeries.Statements.Heat

namespace Parisi.PinSeries.Proofs

private theorem lin_abs_le_of_entries {I : Type} [Fintype I] (a z : I → ℝ) (K0 : ℝ)
    (hK0 : ∀ j, |a j| ≤ K0) :
    |Parisi.Local.lin a z| ≤ K0 * ∑ j, |z j| := by
  unfold Parisi.Local.lin
  rw [Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hK0 j) (abs_nonneg _)

private theorem psZ_le_of_lin_le {I S : Type} [Fintype I] [Fintype S]
    (A : S → I → ℝ) (w : S → ℝ) (z : I → ℝ) (C : ℝ) (hw : ∀ h, 0 ≤ w h)
    (hl : ∀ h, Parisi.Local.lin (A h) z ≤ C) :
    Parisi.psZ A w z ≤ (∑ h, w h) * Real.exp C := by
  unfold Parisi.psZ
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (hl h)) (hw h)

private theorem neg_const_le_psZ {I S : Type} [Fintype I] [Fintype S]
    (A : S → I → ℝ) (w : S → ℝ) (z : I → ℝ) (C : ℝ) (hw : ∀ h, 0 ≤ w h)
    (hl : ∀ h, -C ≤ Parisi.Local.lin (A h) z) :
    (∑ h, w h) * Real.exp (-C) ≤ Parisi.psZ A w z := by
  unfold Parisi.psZ
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (hl h)) (hw h)

private theorem entries_bound {I S : Type} [Fintype I] [Fintype S]
    (A : S → I → ℝ) : ∀ h j, |A h j| ≤ ∑ h', ∑ j', |A h' j'| := by
  intro h j
  refine le_trans ?_ (Finset.single_le_sum (f := fun h' => ∑ j', |A h' j'|)
    (fun h' _ => Finset.sum_nonneg fun j' _ => abs_nonneg _) (Finset.mem_univ h))
  exact Finset.single_le_sum (f := fun j' => |A h j'|)
    (fun j' _ => abs_nonneg _) (Finset.mem_univ j)

public theorem PsLogSize : Parisi.PsLogSizeStatement := by
  unfold Parisi.PsLogSizeStatement
  intro hZ I S _ _ A w hw
  unfold Parisi.psBase at hw
  obtain ⟨K0, hK0def⟩ : ∃ x : ℝ, x = ∑ h, ∑ j, |A h j| := ⟨_, rfl⟩
  have hK0 : 0 ≤ K0 := by
    rw [hK0def]
    exact Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hA : ∀ h j, |A h j| ≤ K0 := by
    intro h j
    rw [hK0def]
    exact entries_bound A h j
  have hW : 0 < ∑ h, w h := hw.2
  refine ⟨|Real.log (∑ h, w h)| + K0 + 1,
    by linarith [abs_nonneg (Real.log (∑ h, w h))], ?_⟩
  intro z
  have hpos : 0 < Parisi.psZ A w z := hZ I S A w ⟨hw.1, hW⟩ z
  have hlin : ∀ h, |Parisi.Local.lin (A h) z| ≤ K0 * ∑ j, |z j| :=
    fun h => lin_abs_le_of_entries (A h) z K0 (hA h)
  have hS : 0 ≤ ∑ j, |z j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hup := psZ_le_of_lin_le A w z (K0 * ∑ j, |z j|) hw.1
    (fun h => (abs_le.mp (hlin h)).2)
  have hlo := neg_const_le_psZ A w z (K0 * ∑ j, |z j|) hw.1
    (fun h => (abs_le.mp (hlin h)).1)
  have l1 : Real.log (Parisi.psZ A w z) ≤ Real.log (∑ h, w h) + K0 * ∑ j, |z j| := by
    calc Real.log (Parisi.psZ A w z)
        ≤ Real.log ((∑ h, w h) * Real.exp (K0 * ∑ j, |z j|)) := Real.log_le_log hpos hup
      _ = Real.log (∑ h, w h) + K0 * ∑ j, |z j| := by
        rw [Real.log_mul hW.ne' (Real.exp_pos _).ne', Real.log_exp]
  have l2 : Real.log (∑ h, w h) - K0 * ∑ j, |z j| ≤ Real.log (Parisi.psZ A w z) := by
    have h2 := Real.log_le_log
      (mul_pos hW (Real.exp_pos (-(K0 * ∑ j, |z j|)))) hlo
    rw [Real.log_mul hW.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    linarith
  have hKS : |Real.log (∑ h, w h)| + K0 * ∑ j, |z j|
      ≤ (|Real.log (∑ h, w h)| + K0 + 1) * (1 + ∑ j, |z j|) := by
    nlinarith [mul_nonneg (abs_nonneg (Real.log (∑ h, w h))) hS]
  rw [abs_le]
  constructor
  · linarith [l2, neg_abs_le (Real.log (∑ h, w h))]
  · linarith [l1, le_abs_self (Real.log (∑ h, w h))]

end Parisi.PinSeries.Proofs
