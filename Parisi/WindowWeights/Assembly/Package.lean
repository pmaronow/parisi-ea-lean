module
public import Parisi.Packages.Interface
public import Parisi.WindowWeights.Assembly.Quadratic
public import Parisi.WindowWeights.Assembly.Integrals
public import Parisi.WindowWeights.Assembly.Weights
public import Parisi.WindowWeights.Assembly.Expansion

public section
namespace Parisi
open Contracts Main

theorem wwPackage_of_weights_expansion_diagonal_quadratic
    (hw : wwWeightsStatement) (he : wwExpansionStatement)
    (hd : wwUnitDiagonalStatement) (hq : wwQuadraticStatement) :
    WindowWeightsPackageStatement := by
  intro _ ht hr d L x A
  obtain ⟨hz, ha, hs⟩ := hw ht d L x A
  refine ⟨hz, ha, hs, ?_⟩
  intro p m ε hm hε hp
  rw [he ht hr d L x A p]
  exact hq _ (weightDiff A x) (fun y z => mixed (finite p d L) y z .same)
    m ε _ hz ha hs (hd _ (finite p d L)) hm hε hp

theorem windowWeightsPackage_of_leaves
    (q1 : wwCenterStatement) (q2 : wwDiagonalStatement)
    (q3 : wwResidualEntryStatement) (q4 : wwResidualSumStatement)
    (i1 : wwBoundedIntegralsStatement) (i2 : wwIntegralPairsStatement)
    (w1 : wwWindowMassStatement) (w2 : wwWindowActionStatement)
    (w3 : wwAbsDiffStatement) (w4 : wwSquareDiffStatement)
    (e1 : wwSiteProductsStatement) (e2 : wwSquareExpansionStatement)
    (e3 : wwUnitDiagonalStatement) : WindowWeightsPackageStatement := by
  have hm := wwMixPairs_of_bounded_integralPairs i1 i2
  have hw := wwWeightedExpansion_of_products_square_mix e1 e2 hm
  exact wwPackage_of_weights_expansion_diagonal_quadratic
    (wwWeights_of_mass_abs_square w1 w3 w4)
    (wwExpansion_of_difference_weighted (wwDifference_of_action w2) hw)
    e3 (wwQuadratic_of_expansion_residual (wwQuadraticExpansion_of_center_diagonal q1 q2) q3 q4)

end Parisi
