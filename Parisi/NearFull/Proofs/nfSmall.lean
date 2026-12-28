module
public import Parisi.NearFull.Statements.Selection

namespace Parisi.NearFull.Proofs

open MeasureTheory Filter Set Topology

public theorem nfSmall : Parisi.nfSmallStatement := by
  unfold Parisi.nfSmallStatement
  intro hRet p C D hreg ε hε
  obtain ⟨hInt, hLim⟩ := hRet p C D hreg
  unfold Parisi.Local.regular at hreg
  obtain ⟨-, -, hDef, hThin⟩ := hreg
  have hpos1 : (0 : ℝ) < ε ^ 2 / 8 := div_pos (pow_pos hε 2) (by norm_num)
  have hpos2 : (0 : ℝ) < ε / 4 := div_pos hε (by norm_num)
  have hsum : Tendsto (fun n => Parisi.Local.defect (D n).K +
      3 * Parisi.Local.thin (D n).K) atTop (𝓝 (0 + 3 * 0)) :=
    hDef.add (hThin.const_mul 3)
  have hzero : (0 : ℝ) + 3 * 0 < ε / 4 := by
    rw [mul_zero, add_zero]
    exact hpos2
  have h1 : ∀ᶠ n in atTop,
      (∫ α in Ioo (0 : ℝ) 1, Parisi.Local.meanGap p (D n).K α) < ε ^ 2 / 8 :=
    hLim.eventually_lt_const hpos1
  have h2 : ∀ᶠ n in atTop,
      Parisi.Local.defect (D n).K + 3 * Parisi.Local.thin (D n).K < ε / 4 :=
    hsum.eventually_lt_const hzero
  filter_upwards [h1, h2] with n h1n h2n
  exact ⟨hInt n, h1n, h2n⟩

end Parisi.NearFull.Proofs
