module
public import Parisi.AuxLevel.Statements.Regularity

namespace Parisi.AuxLevel.Proofs

private theorem norm_shift_le {ι : Type} [Fintype ι] (u y : ι → ℝ) (s : ℝ) (hs : 0 ≤ s) :
    ‖fun i => u i + s * y i‖ ≤ ‖u‖ + s * ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg
    (add_nonneg (norm_nonneg _) (mul_nonneg hs (norm_nonneg _)))).2 fun i => ?_
  have hu : ‖u i‖ ≤ ‖u‖ := norm_le_pi_norm u i
  have hy : ‖y i‖ ≤ ‖y‖ := norm_le_pi_norm y i
  show ‖u i + s * y i‖ ≤ ‖u‖ + s * ‖y‖
  calc ‖u i + s * y i‖ ≤ ‖u i‖ + ‖s * y i‖ := norm_add_le _ _
    _ = ‖u i‖ + s * ‖y i‖ := by rw [norm_mul, Real.norm_of_nonneg hs]
    _ ≤ ‖u‖ + s * ‖y‖ := add_le_add hu (mul_le_mul_of_nonneg_left hy hs)

private theorem norm_le_sum_abs {ι : Type} [Fintype ι] (y : ι → ℝ) :
    ‖y‖ ≤ ∑ i, |y i| := by
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (y i))).2
    fun i => ?_
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun j => |y j|) (fun j _ => abs_nonneg (y j))
    (Finset.mem_univ i)

private theorem exp_tilt_le {ι : Type} [Fintype ι] (f : (ι → ℝ) → ℝ) (a s N c0 R : ℝ)
    (u y : ι → ℝ) (ha : 0 < a) (hs : 0 ≤ s) (hN : 0 ≤ N) (hc0 : 0 ≤ c0) (hR : 0 ≤ R)
    (hf : ∀ z, f z ≤ c0 + N * ‖z‖) (hu : ‖u‖ ≤ R) :
    a * f (fun i => u i + s * y i) ≤ a * (c0 + N * R + N * s) * (1 + ∑ i, |y i|) := by
  have hSnn : 0 ≤ ∑ i, |y i| := Finset.sum_nonneg fun i _ => abs_nonneg (y i)
  have hz : ‖fun i => u i + s * y i‖ ≤ R + s * ∑ i, |y i| :=
    (norm_shift_le u y s hs).trans
      (add_le_add hu (mul_le_mul_of_nonneg_left (norm_le_sum_abs y) hs))
  have hf' : f (fun i => u i + s * y i) ≤ c0 + N * (R + s * ∑ i, |y i|) :=
    (hf (fun i => u i + s * y i)).trans
      (add_le_add (le_refl c0) (mul_le_mul_of_nonneg_left hz hN))
  have h1 : a * f (fun i => u i + s * y i) ≤ a * (c0 + N * (R + s * ∑ i, |y i|)) :=
    mul_le_mul_of_nonneg_left hf' ha.le
  have key : 0 ≤ a * N * s + a * (c0 + N * R) * ∑ i, |y i| :=
    add_nonneg (mul_nonneg (mul_nonneg ha.le hN) hs)
      (mul_nonneg (mul_nonneg ha.le (add_nonneg hc0 (mul_nonneg hN hR))) hSnn)
  have expand : a * (c0 + N * R + N * s) * (1 + ∑ i, |y i|)
      = a * (c0 + N * (R + s * ∑ i, |y i|)) + (a * N * s + a * (c0 + N * R) * ∑ i, |y i|) := by
    ring
  linarith

public theorem ALTiltDom : Parisi.ALTiltDomStatement := by
  intro hM d L n hlip a H ha
  unfold Parisi.alDom
  intro x
  have hN : 0 ≤ Parisi.alN d L := by
    unfold Parisi.alN
    positivity
  have hf : ∀ z : Parisi.Spatial.Vec d L,
      Parisi.Spatial.backward H 1 n z ≤
        |Parisi.Spatial.backward H 1 n 0| + Parisi.alN d L * ‖z‖ := by
    intro z
    have h := hlip H H z 0
    simp only [sub_self, norm_zero, zero_add, sub_zero] at h
    linarith [le_abs_self (Parisi.Spatial.backward H 1 n z - Parisi.Spatial.backward H 1 n 0),
      le_abs_self (Parisi.Spatial.backward H 1 n 0)]
  refine ⟨Parisi.Local.envelope
      (a * (|Parisi.Spatial.backward H 1 n 0| + Parisi.alN d L * (1 + ‖x‖)
        + Parisi.alN d L * Real.sqrt (Parisi.Spatial.delta d))),
    hM _ _, ?_⟩
  intro u hu y
  have hu' : ‖u‖ ≤ 1 + ‖x‖ := by
    have h := norm_add_le (u - x) x
    rw [sub_add_cancel] at h
    linarith
  unfold Parisi.alW Parisi.alStep Parisi.Local.envelope
  apply Real.exp_le_exp.mpr
  exact exp_tilt_le (Parisi.Spatial.backward H 1 n) a (Real.sqrt (Parisi.Spatial.delta d))
    (Parisi.alN d L) (|Parisi.Spatial.backward H 1 n 0|) (1 + ‖x‖) u y ha
    (Real.sqrt_nonneg _) hN (abs_nonneg _) (by positivity) hf hu'

end Parisi.AuxLevel.Proofs
