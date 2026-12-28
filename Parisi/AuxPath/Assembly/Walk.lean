module
public import Parisi.AuxPath.Statements.Walk

public section
namespace Parisi

theorem auxPathWalk_of_leaves (norm : auxPathNormalizeStatement)
    (step : auxPathStepStatement) (pos : auxPathPositionStatement)
    (tail : auxPathTailStatement) (meas : auxPathCurveMeasStatement)
    (der : auxPathDerivMeasStatement) (spin : auxPathSpinJetStatement)
    (zero : auxPathCurveZeroStatement) (family : auxPathCurveFamilyStatement)
    (succ : auxPathCurveStepStatement) (tilt : auxPathTiltStatement) :
    auxPathWalkStatement := by
  intro d L ha H s j hj
  induction j with
  | zero => exact zero spin d L H s
  | succ j ih =>
    exact succ norm step pos tail meas der family tilt d L ha H s j hj
      (ih (Nat.le_of_succ_le hj))

end Parisi
