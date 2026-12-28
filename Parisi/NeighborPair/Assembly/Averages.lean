module
public import Parisi.NeighborPair.Statements.Averages
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

public section
open MeasureTheory
namespace Parisi
open Contracts Main

theorem npNested_of_probability (hb : npProbabilityBoundStatement)
    (hk : npKernelMeasurableStatement) : npNestedStatement := by
  intro V P F hr hf hu
  have hi := fun G : Law (Spin V) => hb _ (replicas G) F hf hu
  have hi' := fun G => (hi G).1
  have hm := hk V F hr hf hi'
  have ho := hb _ P _ hm (fun G => (hi G).2)
  exact ⟨⟨hf, hi', hm, ho.1⟩, ho.2⟩

theorem npMixedBound_of_nested (hn : npNestedStatement)
    (hm : npPairMeasurableStatement) (he : npPairEligibleStatement)
    (hr : ReplicasStatement) : npMixedBoundStatement := by
  intro d L P x z c
  exact hn _ P (npPairTest x z c) (hr.1 _).1 (hm d L x z c) (he d L x z c).2

theorem npWindowProduct_of_replicas (hr : ReplicasStatement) :
    npWindowProductStatement := by
  intro d L x z c σ
  have hw := fun A : Window (Torus d L) => (hr.2.2.2.1 _ A).2.2.2 σ
  dsimp only
  rw [hw (neighbors x), hw (neighbors z), div_mul_div_comm, Finset.sum_mul_sum,
    Finset.card_product, Nat.cast_mul, Finset.sum_product]
  rfl

theorem npWindowAverage_of_product (hp : npWindowProductStatement)
    (hi : npMeanInterchangeStatement) (hb : npMixedBoundStatement) :
    npWindowAverageStatement := by
  intro p d L x z c
  let S := (neighbors x).val ×ˢ (neighbors z).val
  let F := fun w : Torus d L × Torus d L => npPairTest w.1 w.2 c
  have hs : S.Nonempty := (neighbors x).property.product (neighbors z).property
  have hav := hi _ _ (finite p d L) S F hs (fun w _ => (hb d L _ w.1 w.2 c).1)
  have heq : (fun σ => (window (neighbors x) σ 0 1).val *
      (window (neighbors z) σ c.labels.1 c.labels.2).val) =
      (fun σ => (∑ w ∈ S, F w σ) / S.card) := funext (hp d L x z c)
  unfold neighborMixed
  rw [heq]
  exact hav

end Parisi
