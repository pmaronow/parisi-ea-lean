module
public import Parisi.Guerra.Statements.Trials

namespace Parisi.Guerra.Proofs

open MeasureTheory ProbabilityTheory

private lemma guerraEval_measurePreserving (p : Parameters) (V : Type) [Fintype V] (i : V) :
    MeasurePreserving (Function.eval i) (Parisi.guerraFields p V)
      (gaussianReal 0 p.γ.toNNReal) :=
  measurePreserving_eval (fun _ : V => gaussianReal 0 p.γ.toNNReal) i

public theorem GuerraFieldEval : Parisi.GuerraFieldEvalStatement := by
  intro p V _ f hf i
  have hmp := guerraEval_measurePreserving p V i
  have hmap : Measure.map (Function.eval i) (Parisi.guerraFields p V) =
      gaussianReal 0 p.γ.toNNReal := hmp.map_eq
  have hfm : AEStronglyMeasurable f
      (Measure.map (Function.eval i) (Parisi.guerraFields p V)) := by
    rw [hmap]
    exact hf.aestronglyMeasurable
  refine ⟨hmp.integrable_comp_of_integrable hf, ?_⟩
  have key := integral_map hmp.measurable.aemeasurable hfm
  rw [hmap] at key
  exact key.symm

end Parisi.Guerra.Proofs
