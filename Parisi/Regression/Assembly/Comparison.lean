module
public import Parisi.Regression.Statements.Comparison

public section
open MeasureTheory
namespace Parisi
open Local

theorem RegComparison_of_shift (sample : RegSampleSiteStatement) (ind : RegIndependentStatement)
    (boltz : RegBoltzmannStatement) (maps : RegKernelMapsStatement) (rows : RegRowsStatement)
    (test : RegTestAtStatement) (field : RegFieldTestStatement) (split : RegFieldSplitStatement)
    (shift : RegComplexShiftStatement) : RegComparisonStatement := by
  intro rep fields p C s T M h
  have m := (maps p C s (boltz s.U).1).1
  have ht := test rep s.U T M h
  have eq := fun v => split p C s v T M h ht m (ind _ _) ((sample rep p C s).2 _)
  have r := rows p C s
  have b := shift fields s.U p.γ (regV p s) p.hγ r.1 _ M (field p C s T M m ht)
  rw [← eq, ← eq, r.2.2.1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq p.ht.le,
    ← mul_assoc] at b
  exact b

end Parisi
