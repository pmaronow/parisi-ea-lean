module
public import Parisi.Maxima.Statements.Increments

namespace Parisi.Maxima.Proofs

private lemma sqNorm_sub_pos {J : Type} [Fintype J] {a b : J → ℝ} (hab : a ≠ b) :
    0 < Parisi.Local.sqNorm (a - b) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
  unfold Parisi.Local.sqNorm
  refine Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ j, ?_⟩
  rw [Pi.sub_apply]
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr hj)

public theorem MaximaPositiveLip : Parisi.MaximaPositiveLipStatement := by
  intro I J _ _ a b f hab hf
  have hpos : 0 < Parisi.Local.sqNorm (a - b) := sqNorm_sub_pos hab
  intro D
  have hD2 : D ^ 2 = Parisi.Local.sqNorm (a - b) := Real.sq_sqrt hpos.le
  refine ⟨Real.sqrt_pos.mpr hpos, hD2, ?_⟩
  unfold Parisi.Local.lip
  intro x y
  rw [hD2]
  exact hf x y

end Parisi.Maxima.Proofs
