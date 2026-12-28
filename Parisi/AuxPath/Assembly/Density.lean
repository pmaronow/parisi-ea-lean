module
public import Parisi.AuxPath.Statements.Density

public section
namespace Parisi

theorem auxPathDensity_of_leaves
    (cons : auxPathConsStatement) (split : auxPathSplitStatement)
    (step : auxPathDensityStepStatement) (root : auxPathDensityRootStatement)
    (meas : auxPathWeightMeasStatement) (base : auxPathFlatZeroStatement)
    (mass : auxPathMassStepStatement) (int : auxPathWeightIntStatement)
    (advance : auxPathFlatStepStatement) (avg : auxPathAverageIntStatement)
    (join : auxPathAverageJoinStatement) (pos : auxPathPositionStatement)
    (norm : auxPathNormalizeStatement) (reg : auxPathStepStatement) :
    auxPathFlatStatement ∧ auxPathAverageStatement := by
  have flat : auxPathFlatStatement := by
    intro d L ha H s j hj
    induction j with
    | zero => exact base d L H s
    | succ j ih =>
      have prev := ih (Nat.le_of_succ_le hj)
      exact advance cons pos step meas int d L ha H s j hj prev
        (mass cons pos step meas norm reg d L ha H s j hj prev)
  exact ⟨flat, join split root flat meas int avg⟩

end Parisi
