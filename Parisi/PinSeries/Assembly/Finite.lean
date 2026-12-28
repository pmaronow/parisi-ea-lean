module
public import Parisi.PinSeries.Statements.Finite

public section
namespace Parisi
open Contracts Spatial

theorem psReadComparison_of_blocks (heat : PsHeatComparisonStatement)
    (spin : SpinKernelStatement) (tuple : PsTupleStatement) (pos : PsZPositiveStatement)
    (base : PsBaseWeightsStatement) (ratio : PsPinRatioStatement)
    (prod : PsProductBlockStatement) (read : PsReadRuleStatement)
    (control : PsTupleControlStatement) (add : PsCompareSumStatement) :
    PsReadComparisonStatement := by
  intro d L I J _ _ _ A w B M D hw hD hA n U hU hn q hq
  have hsum := read spin tuple pos base ratio prod d L I J A w B hw n q U hU
  rw [funext hsum]
  let F := fun (p : (Fin n → PsSpin d L) × (Fin n → J)) =>
    (psBlock A w B q p.1 p.2).f
  let c := fun (p : (Fin n → PsSpin d L) × (Fin n → J)) =>
    U (fill n p.1) * ∏ r, w (p.2 r)
  have ha : ∀ p, 0 ≤ c p :=
    fun p => mul_nonneg (hn _) (Finset.prod_nonneg fun _ _ => hw.1 _)
  have hs := add I _ M (psFactor n q D) F c ha (fun p =>
    heat I _ (psBlock A w B q p.1 p.2) M _ D (base d L J w hw B)
      (control d L I J A w B M D hD hA n q hq p.1 p.2))
  simpa only [Fintype.sum_prod_type, F, c] using hs

end Parisi
