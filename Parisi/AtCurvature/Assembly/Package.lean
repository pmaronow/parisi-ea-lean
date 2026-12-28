module
public import Parisi.AtCurvature.Assembly.Threshold
public import Parisi.AtCurvature.Statements.Pair
public import Parisi.Packages.Interface

public section
namespace Parisi
open AtCurvature

theorem atCurvaturePackage_of_leaves
    (fields : FieldIdentitiesStatement) (chen : ChenStatement) (pair : PublicPairStatement) :
    Contracts.AtCurvaturePackageStatement := by
  have stable := stableOnPair_of_point_chen_dirac (selectedPoint_of_fields fields) chen diracLaw
  intro roots recursions minima _gaussian p
  exact stable p (roots.1 p).1 (pair recursions minima p)

end Parisi
