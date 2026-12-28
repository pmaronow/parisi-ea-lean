module
public import Parisi.CavityApproximation.Statements.Square

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Cascade Contracts

theorem caSquare_of_table (mom : caMomentsStatement) (mgf : caExpStatement)
    (pairs : caPairsStatement) (pi : caProdIntStatement) (pv : caPairValuesStatement)
    (cnt : caCellCountStatement) (pa : caProductAvgStatement) (ai : caAvgIntegralStatement)
    (mixed : caMixedStatement) (expand : caExpandSqStatement) (arith : caSquareArithStatement)
    (comb : caSquareCombineStatement) : caSquareStatement := by
  intro p C hC P hP m n hn hnm h
  have hc := fun j => (mom j (caMix p P j) (p.t*C) (mgf p C hC P hP j) h).1
  obtain ⟨tab, ha, hb⟩ := pv pi m (lt_of_le_of_lt hn hnm) _ _ h _ (hc m) (hc 2)
    (pairs p C P hP m)
  have hk : 0 ≤ caK (p.t*C) := mul_nonneg (zero_le_two) (Real.exp_pos _).le
  exact comb expand arith m n hnm.le _ h _ _ _ hn ha hb hk (mixed pa ai cnt m _ h _ _ tab)

end Parisi
