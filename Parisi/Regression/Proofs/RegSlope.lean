module
public import Parisi.Regression.Statements.Residual

namespace Parisi.Regression.Proofs

private theorem regSlope_inr {C : Parisi.Local.Radius} (p : Parameters) (s : RegSite C) (e : Edge s.U) :
    Parisi.regSlope p s (Sum.inr e) = 0 := rfl

private theorem sqNorm_regSlope_le {C : Parisi.Local.Radius} (p : Parameters) (s : RegSite C)
    (hyp : ∀ j : s.U, Parisi.regSlope p s (Sum.inl j) ^ 2 ≤ Parisi.regV p s j ^ 2 / p.γ) :
    Parisi.Local.sqNorm (Parisi.regSlope p s) ≤ ∑ j, Parisi.regV p s j ^ 2 / p.γ := by
  unfold Parisi.Local.sqNorm
  rw [Fintype.sum_sum_type]
  have hz : ∀ e, Parisi.regSlope p s (Sum.inr e) ^ 2 = 0 := fun e => by
    rw [regSlope_inr]; norm_num
  simp only [hz, Finset.sum_const_zero, add_zero]
  exact Finset.sum_le_sum fun j _ => hyp j

public theorem RegSlope : Parisi.RegSlopeStatement := by
  intro p C s hR hyp
  have hsum := sqNorm_regSlope_le p s (fun j => (hyp j).2)
  rw [← Finset.sum_div] at hsum
  have hq : Parisi.Local.sqNorm (Parisi.regV p s) = p.t ^ 2 * Parisi.regB s := hR.2.2.1
  calc Parisi.Local.sqNorm (Parisi.regSlope p s)
      ≤ (∑ j, Parisi.regV p s j ^ 2) / p.γ := hsum
    _ = Parisi.Local.sqNorm (Parisi.regV p s) / p.γ := rfl
    _ = p.t ^ 2 * Parisi.regB s / p.γ := by rw [hq]
    _ = Parisi.regD p * Parisi.regB s := by unfold Parisi.regD; ring

end Parisi.Regression.Proofs
