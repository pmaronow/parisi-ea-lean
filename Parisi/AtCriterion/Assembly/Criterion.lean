module

public import Parisi.AtCriterion.Statements.Directions
public import Parisi.Packages.Interface

@[expose] public section
namespace Parisi.AtCriterion
open Parisi.Contracts

theorem directions : DirectionsStatement := forall_and

theorem criterion_of_directions (join : DirectionsStatement)
    (strict : AtVariationStatement) (weak : AtCurvatureStatement) : AtCriterionStatement :=
  join.mpr ⟨strict, weak⟩

theorem package : AtCriterionPackageStatement :=
  criterion_of_directions directions

end Parisi.AtCriterion
