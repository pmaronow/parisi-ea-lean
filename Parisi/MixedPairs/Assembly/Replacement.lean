module
public import Parisi.MixedPairs.Statements.Replacement
public import Parisi.MixedPairs.Assembly.Expectation

@[expose] public section
noncomputable section
namespace Parisi
open Contracts Main

theorem mixedPairsContraction_of_square (hsq : MixedPairsSquareAverageStatement)
    (hprod : MixedPairsProductsStatement) : MixedPairsContractionStatement := by
  intro V P u v w hu hv hw
  have h := hsq V P _ _ _ (hprod _ u v hu hv).1 (hprod _ u w hu hw).1
    (hprod _ w v hw hv).2 (by
      intro σ
      rw [← mul_sub, mul_pow, sub_sq_comm (w σ) (v σ)]
      exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 (hu.2 σ)))
  exact (Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt h)

theorem mixedPairsReplacement_of_contraction (hr : ReplicasStatement)
    (hentry : MixedPairsEntryStatement) (hcontract : MixedPairsContractionStatement) :
    MixedPairsReplacementStatement := by
  intro p d L x y c
  have he (z : Torus d L) := hentry _ (window (neighbors z)) (hr.2.2.2.1 _ (neighbors z)).1
  exact hcontract _ (finite p d L) _ _ _ (he x 0 1)
    (he y c.labels.1 c.labels.2) (he x c.labels.1 c.labels.2)

theorem mixedPairsReplacement_of_integrals (hr : ReplicasStatement)
    (hb : MixedPairsBoundedIntegralStatement) (hj : MixedPairsSquareIntegralStatement)
    (hentry : MixedPairsEntryStatement) (hprod : MixedPairsProductsStatement) :
    MixedPairsReplacementStatement :=
  mixedPairsReplacement_of_contraction hr hentry
    (mixedPairsContraction_of_square
      (mixedPairsSquareAverage_of_integrals (mixedPairsIntegrability_of_replicas hr hb) hj) hprod)

end Parisi
