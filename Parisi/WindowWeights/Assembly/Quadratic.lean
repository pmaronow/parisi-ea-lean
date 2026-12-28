module
public import Parisi.WindowWeights.Statements.Quadratic
import Mathlib.Tactic.NormNum.Basic

public section
namespace Parisi

theorem wwQuadraticExpansion_of_center_diagonal
    (hc : wwCenterStatement) (hd : wwDiagonalStatement) :
    wwQuadraticExpansionStatement := by
  intro V _ _ w M m hzero hdiag
  exact (hc V w M m hzero).trans (hd V w M m hdiag)

theorem wwQuadratic_of_expansion_residual
    (hx : wwQuadraticExpansionStatement) (he : wwResidualEntryStatement)
    (hs : wwResidualSumStatement) : wwQuadraticStatement := by
  intro V _ _ w M m ε B hzero hmass hsq hdiag hm hε hpair
  rw [hx V w M m hzero hdiag]
  refine add_le_add (mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hm)) ?_
  have h := hs V w (wwOffDiagonal w M m) ε (he V w M m ε hε hpair)
  refine (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right ?_ hε))
  have hn : 0 ≤ ∑ y, |w y| := Finset.sum_nonneg fun y _ => abs_nonneg (w y)
  rw [sq]
  exact (mul_self_le_mul_self hn hmass).trans_eq (by norm_num)

end Parisi
