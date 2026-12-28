module
public import Parisi.MomentBound.Statements.Rows

@[expose] public section
namespace Parisi
open Spatial

theorem mbChanges_of_rows (unitFact : MbUnitStatement) (kernel : MbKernelRowsStatement)
    (rep : MbRepStatement) (bound : MbCoeffBoundsStatement)
    (swap : MbSwapStatement) (energy : MbEnergyStatement) : MbChangesStatement := by
  intro geo d L σ x s
  have hk := kernel geo d L
  exact energy d L x s σ _ (bound d L hk) (swap d L (rep d L (unitFact d L) hk) σ x s)

theorem mbPoint_of_changes (changes : MbChangesStatement) (power : MbDiffPowerStatement)
    (factor : MbFactorStatement) (root : MbSquareRootStatement) : MbPointStatement := by
  intro geo d L m hm σ x s
  obtain ⟨hv, hs⟩ := changes geo d L σ x s
  refine root d L m (mbChange (mbX d L) σ x s) (mbChange (mbPower d L m) σ x s)
    (|mbX d L σ x|^(2*m-2) + (1 / (d.val:ℝ))^(2*m-2)) hm
    (add_nonneg (pow_nonneg (abs_nonneg _) _) (pow_nonneg (by positivity) _)) hs ?_
  intro y
  let a := mbX d L σ x
  let b := swapTest y (y+s) (fun τ => mbX d L τ x) σ
  exact factor d m hm a b (hv y) (power m hm a b)

theorem mbRows_of_children (unitFact : MbUnitStatement) (kernel : MbKernelRowsStatement)
    (rep : MbRepStatement) (bound : MbCoeffBoundsStatement) (xBound : MbXBoundStatement)
    (moveFact : MbMoveStatement) (swap : MbSwapStatement) (energy : MbEnergyStatement)
    (power : MbDiffPowerStatement) (factor : MbFactorStatement)
    (root : MbSquareRootStatement) : MbRowsStatement := by
  have point := mbPoint_of_changes (mbChanges_of_rows unitFact kernel rep bound swap energy)
    power factor root
  intro geo d L
  have hk := kernel geo d L
  have hx := rep d L (unitFact d L) hk
  exact ⟨unitFact d L, hx, xBound d L hx (bound d L hk), moveFact d L hk, point geo d L⟩

end Parisi
