module
public import Parisi.ScalarSmoothing.Statements.Comparison
public import Parisi.ScalarSmoothing.Statements.Grid

@[expose] public section
namespace Parisi.ScalarSmoothing

def RecursionStatement : Prop :=
  KernelStatement ∧ MilestoneStatement ∧ TerminalFactsStatement ∧ ZeroVarianceStatement

def SupplementStatement : Prop :=
  NestedShiftStatement ∧ TopContributionStatement ∧ OrderStatement ∧ ContractionStatement ∧
    GridFactsStatement

end Parisi.ScalarSmoothing
