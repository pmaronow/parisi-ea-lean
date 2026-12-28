module
public import Parisi.OddIteration.Statements.Cost

public section
namespace Parisi

theorem oiCosts_of_leaves (base : oiBaseCostStatement) (pow : oiPowerCostStatement)
    (branch : oiBranchStatement) (step : oiStepCostStatement) (logX : oiLogXStatement)
    (logH : oiLogHBoundStatement) (logG : oiLogGBoundStatement)
    (radius : oiLogRadiusStatement) (logJ : oiLogJBoundStatement) (xi : oiXiBoundStatement)
    (logPin : oiLogPinStatement) (pin : oiPinBoundStatement) (budget : oiBudgetStatement) :
    oiCostsStatement := by
  have h := pow base
  have hh := logH logX
  have hg := logG hh
  exact ⟨h, branch, step h, xi hg (logJ hh radius), pin hg logPin, budget⟩

end Parisi
