module
public import Parisi.ParisiMinimum.Statements.Grid
public import Parisi.ParisiMinimum.Assembly.Grid
public import Parisi.ParisiMinimum.Proofs.TrialLift
public import Parisi.ParisiMinimum.Proofs.GridMatch

namespace Parisi.ParisiMinimum.Proofs

public theorem GridExtension : Parisi.ParisiMinimum.GridExtensionStatement :=
  Parisi.ParisiMinimum.gridExtension_of_leaves
    Parisi.ParisiMinimum.Proofs.TrialLift
    Parisi.ParisiMinimum.Proofs.GridMatch

end Parisi.ParisiMinimum.Proofs
