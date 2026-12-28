module
public import Parisi.AuxLevel.Statements.Gaussian

namespace Parisi.AuxLevel.Proofs

open MeasureTheory

theorem norm_le_abs_sum_aux {J : Type} [Fintype J] (z : J → ℝ) :
    ‖z‖ ≤ ∑ i, |z i| := by
  rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (z i))]
  intro i
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun j => |z j|) (fun j _ => abs_nonneg (z j))
    (Finset.mem_univ i)

theorem sq_le_exp_two_mul_aux {u : ℝ} (hu : 0 ≤ u) : (1 + u) ^ 2 ≤ Real.exp (2 * u) := by
  have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h0 : 0 ≤ 1 + u := by linarith
  have h2 : Real.exp u ^ 2 = Real.exp (2 * u) := by
    rw [sq, ← Real.exp_add, two_mul]
  calc (1 + u) ^ 2 ≤ Real.exp u ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = Real.exp (2 * u) := h2

theorem norm_integrand_le_aux {J : Type} [Fintype J] {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (l f : (J → ℝ) → ℝ) (hlC : ∀ z, |l z| ≤ C * (1 + ‖z‖))
    (hfD : ∀ z, |f z| ≤ D * (1 + ‖z‖) ^ 2) (z : J → ℝ) :
    ‖Real.exp (l z) * f z‖ ≤ D * Parisi.Local.envelope (C + 2) z := by
  have hu0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hS0 : 0 ≤ ∑ i, |z i| := Finset.sum_nonneg fun i _ => abs_nonneg (z i)
  have huS : ‖z‖ ≤ ∑ i, |z i| := norm_le_abs_sum_aux z
  have hexp : Real.exp (l z) ≤ Real.exp (C * (1 + ‖z‖)) :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans (hlC z))
  have key : C * (1 + ‖z‖) + 2 * ‖z‖ ≤ (C + 2) * (1 + ∑ i, |z i|) := by
    nlinarith [mul_le_mul_of_nonneg_left huS hC]
  calc ‖Real.exp (l z) * f z‖ = Real.exp (l z) * |f z| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (C * (1 + ‖z‖)) * (D * (1 + ‖z‖) ^ 2) :=
        mul_le_mul hexp (hfD z) (abs_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp (C * (1 + ‖z‖)) * (D * Real.exp (2 * ‖z‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (sq_le_exp_two_mul_aux hu0) hD) (Real.exp_pos _).le
    _ = D * Real.exp (C * (1 + ‖z‖) + 2 * ‖z‖) := by
        rw [Real.exp_add]; ring
    _ ≤ D * Real.exp ((C + 2) * (1 + ∑ i, |z i|)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr key) hD
    _ = D * Parisi.Local.envelope (C + 2) z := rfl

public theorem ALModerate : Parisi.ALModerateStatement := by
  intro hmom J _ l f hl hL hf
  obtain ⟨C, hC, hlC⟩ := hL
  obtain ⟨hfm, D, hD, hfD⟩ := hf
  have hint : Integrable (fun z => D * Parisi.Local.envelope (C + 2) z)
      (Parisi.iid J).toMeasure :=
    (hmom J (C + 2)).const_mul D
  refine Integrable.mono' hint ?_ ?_
  · exact (hl.exp.mul hfm).aestronglyMeasurable
  · exact ae_of_all _ fun z => norm_integrand_le_aux hC.le hD.le l f hlC hfD z

end Parisi.AuxLevel.Proofs
