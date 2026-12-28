module
public import Parisi.Scales.Statements.Rounding

namespace Parisi.Scales.Proofs

open Filter Topology

private lemma two_mul_le_of_ratio_lt (d : ℕ) (x : ℝ) (hx : 0 < x)
    (h : (d : ℝ) / x < 1 / 2) : 2 * (d : ℝ) ≤ x := by
  have h1 : (d : ℝ) < 1 / 2 * x := (div_lt_iff₀ hx).mp h
  linarith

public theorem scalesLinearTransfer : Parisi.scalesLinearTransferStatement := by
  intro u hu htend
  have hlt : ∀ᶠ d : Parisi.Dim in atTop, (d.val : ℝ) / u d < 1 / 2 :=
    htend.eventually_lt_const (by norm_num)
  filter_upwards [hlt] with d hd
  exact two_mul_le_of_ratio_lt d.val (u d) (hu d) hd

end Parisi.Scales.Proofs
