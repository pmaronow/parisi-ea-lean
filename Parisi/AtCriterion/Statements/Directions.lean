module

public import Parisi.Cascade.Interface

@[expose] public section
namespace Parisi.AtCriterion
open Parisi.Contracts

def DirectionsStatement : Prop :=
  AtCriterionStatement ↔ AtVariationStatement ∧ AtCurvatureStatement

end Parisi.AtCriterion
