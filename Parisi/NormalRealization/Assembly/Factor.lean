module
public import Parisi.NormalRealization.Statements.Factor

public section
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace Parisi

theorem nrFactor_of_sqrt (regular : nrSqrtRegularStatement) (rows : nrSqrtRowsStatement) :
    nrFactorStatement := by
  intro I _ _
  exact ⟨fun A i j => CFC.sqrt A i j, (regular I).1, (regular I).2, rows I⟩

end Parisi
