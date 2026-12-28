module
public import Parisi.WindowWeights.Statements.Integrals

public section
namespace Parisi
open MeasureTheory

theorem wwMixPairs_of_bounded_integralPairs
    (hb : wwBoundedIntegralsStatement) (hp : wwIntegralPairsStatement) :
    wwMixPairsStatement := by
  intro V X Y _ _ _ P K w f C hK hf hC
  have ht := fun y z => hb X Y P K (f y z) C hK (hf y z) (hC y z)
  have hi := fun x => hp V Y (K x).toMeasure w f hf (fun y z => (ht y z).1 x)
  let g := fun y z x => ∫ s, f y z s ∂(K x).toMeasure
  have ho := hp V X P.toMeasure w g (fun y z => (ht y z).2.1) (fun y z => (ht y z).2.2)
  have heq : (fun x => ∫ s, wwPairSum w f s ∂(K x).toMeasure) = wwPairSum w g :=
    funext fun x => (hi x).2.2
  obtain ⟨x₀⟩ := P.nonempty
  refine ⟨(hi x₀).1, fun x => (hi x).2.1, ?_⟩
  rw [heq]
  exact ho

end Parisi
