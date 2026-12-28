module
public import Parisi.Branch.Statements.Shift

namespace Parisi.Branch.Proofs

open Parisi Parisi.Branch

private lemma rn_pos_aux (p : Parameters) (a h : ℝ) : 0 < rn p a h :=
  Real.exp_pos _

private lemma cap_nonneg_aux {R u : ℝ} (hR : 0 < R) (hu : 0 < u) :
    0 ≤ R * u / (R + u) :=
  div_nonneg (mul_nonneg hR.le hu.le) (by linarith)

private lemma cap_le_aux {R u : ℝ} (hR : 0 < R) (hu : 0 < u) :
    R * u / (R + u) ≤ R := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_pos hR hR]

private lemma sub_cap_eq_aux {R u : ℝ} (hR : 0 < R) (hu : 0 < u) :
    u - R * u / (R + u) = u ^ 2 / (R + u) := by
  have hd : R + u ≠ 0 := (by linarith : (0:ℝ) < R + u).ne'
  field_simp
  ring

private lemma sub_cap_le_aux {R u : ℝ} (hR : 0 < R) (hu : 0 < u) :
    u ^ 2 / (R + u) ≤ u ^ 2 / R :=
  div_le_div_of_nonneg_left (sq_nonneg u) hR (by linarith)

private lemma cap_measurable_aux (p : Parameters) (a R : ℝ) :
    Measurable (fun h : ℝ => R * rn p a h / (R + rn p a h)) := by
  have hexp : Measurable (fun h : ℝ => rn p a h) := by
    unfold rn
    exact Real.continuous_exp.measurable.comp (by fun_prop)
  exact (measurable_const.mul hexp).div (measurable_const.add hexp)

public theorem BranchCap : Parisi.BranchCapStatement := by
  unfold BranchCapStatement bounded
  intro p a R hR
  refine ⟨⟨hR.le, cap_measurable_aux p a R, fun h => ?_⟩, fun h => ?_⟩
  · show |R * rn p a h / (R + rn p a h)| ≤ R
    have hu := rn_pos_aux p a h
    rw [abs_of_nonneg (cap_nonneg_aux hR hu)]
    exact cap_le_aux hR hu
  · show |rn p a h - R * rn p a h / (R + rn p a h)| ≤ (rn p a h) ^ 2 / R
    have hu := rn_pos_aux p a h
    rw [sub_cap_eq_aux hR hu, abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith))]
    exact sub_cap_le_aux hR hu

end Parisi.Branch.Proofs
