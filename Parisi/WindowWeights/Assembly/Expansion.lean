module
public import Parisi.WindowWeights.Statements.Expansion
public import Parisi.WindowWeights.Statements.Weights

public section
namespace Parisi
open Contracts Main

theorem wwWeightedExpansion_of_products_square_mix
    (hu : wwSiteProductsStatement) (hs : wwSquareExpansionStatement)
    (hm : wwMixPairsStatement) : wwWeightedExpansionStatement := by
  intro hr V _ P w
  let f := fun (y z : V) (σ : ℕ → Spin V) => u σ 0 1 y * u σ 0 1 z
  have heq : (fun σ => (weighted w σ 0 1) ^ 2) = wwPairSum w f := funext (hs V w)
  dsimp only
  rw [heq]
  exact hm V (Law (Spin V)) (ℕ → Spin V) P replicas w f 1
    (hr.1 (Spin V)).1 (fun y z => (hu V y z).1) (fun y z => (hu V y z).2)

theorem wwExpansion_of_difference_weighted
    (hd : wwDifferenceStatement) (hw : wwWeightedExpansionStatement) :
    wwExpansionStatement := by
  intro ht hr d L x A p
  have heq := hd ht hr d L x A
  have h := hw hr _ (finite p d L) (weightDiff A x)
  unfold centerError
  simp only [heq]
  exact h.2.2.2.2

end Parisi
