module
public import Parisi.Permutations.Statements.Trace
import Mathlib.Tactic.Linarith

public section
namespace Parisi
open Local

theorem permTraceCore_of_rows (hend : PermEndpointStatement)
    (hfold : PermTraceFoldStatement) (hrow : PermTraceRowStatement) :
    PermTraceCoreStatement := by
  intro p V _ _ _ K hK hsym hdiag hsign
  have hsum : 0 ≤ ∑ x, ∑ y, K x y * transposition p K x y := by
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    by_cases h : x = y
    · subst y
      rw [hK.2.2, zero_mul]
    · exact mul_nonneg (hK.2.1 x y) (hsign x y h)
  rw [hfold V K (pairQ p K) (permCross K (pairQ p K)) (transposition p K)
    hK.1 (hend p V K hK hsym hdiag)] at hsum
  simp_rw [hrow V K (pairQ p K), Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  unfold mean
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hsum]) (Nat.cast_nonneg _)

theorem permTraceReduction_of_bounds (hcore : PermTraceCoreStatement)
    (hdiag : PermDiagonalStatement) (hthin : PermThinStatement)
    (habs : PermMeanAbsStatement) (hcost : PermRowCostStatement) :
    PermTraceReductionStatement := by
  intro p V _ _ _ K C hK hC hsym hone hQ hfirst hsecond hsign
  have hd := hdiag V K (pairQ p K) hK hQ
  have hrow := hcost V K C (fun i => permCross K (pairQ p K) i i)
    (fun i => ⟨(hd i).1, (hd i).2.trans (hC i)⟩) (habs V (fun i => row K i - 1))
  rw [hsecond, hfirst]
  exact (hcore p V K hK hsym hone hsign).trans
    (add_le_add hrow (hthin V K (pairQ p K) fun i j => (hQ i j).1))

end Parisi
