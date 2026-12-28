module
public import Parisi.ParisiMinimum.Statements.Pair
public import Parisi.ParisiMinimum.Assembly.Pair
public import Parisi.ParisiMinimum.Proofs.GridExtension
public import Parisi.ParisiMinimum.Proofs.Scale

namespace Parisi.ParisiMinimum.Proofs

public theorem SelectedPair : Parisi.ParisiMinimum.SelectedPairStatement :=
  Parisi.ParisiMinimum.selectedPair_of_leaves
    Parisi.ParisiMinimum.Proofs.GridExtension
    Parisi.ParisiMinimum.Proofs.Scale

end Parisi.ParisiMinimum.Proofs
