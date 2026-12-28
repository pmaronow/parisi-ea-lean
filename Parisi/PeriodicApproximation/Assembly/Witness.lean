module

public import Parisi.PeriodicApproximation.Statements.Witness

@[expose] public section
open MeasureTheory Filter Topology
namespace Parisi

theorem paFiniteTest_of_marginal (hm : PaReplicaMapStatement) (hl : PaMarginalStatement)
    (ht : PaStateIntegralStatement) : PaFiniteTestStatement := by
  intro hs hw p d L H
  obtain ⟨hmeas, heq⟩ := hl hs p d L (hm d L).1
  have h₁ := ht hw d _ (periodicLaw p d L) Prod.snd measurable_snd H
  have h₂ := ht hw d _ (finite p d L) (fun G => G.map (paRepeat L)) hmeas H
  rw [← h₁.2.2.2, heq, h₂.2.2.2]

theorem paSideTop : PaSideTopStatement := by
  intro L hl
  have hv : StrictMono (fun n => (L n).val) := fun _ _ h => hl h
  exact tendsto_atTop.2 fun b => (tendsto_atTop.1 hv.tendsto_atTop b.val)

theorem paWitness_of_tests (hf : PaFiniteTestStatement) (ht : PaStateIntegralStatement)
    (hu : PaSideTopStatement) : PaWitnessStatement := by
  intro hs hw p d P
  obtain ⟨L, hl, hlim⟩ := P.property
  refine ⟨L, hl, hu L hl, fun H => ?_⟩
  have h := hlim (H.compContinuous ⟨Prod.snd, continuous_snd⟩)
  have hp := ht hw d _ P.val Prod.snd measurable_snd H
  change Tendsto _ atTop (𝓝 (∫ G, H G ∂P.val.toMeasure.map Prod.snd))
  rw [hp.2.2.2]
  exact h.congr' (Eventually.of_forall fun n => hf hs hw p d (L n) H)

theorem paWitness_of_leaves (hm : PaReplicaMapStatement) (hl : PaMarginalStatement)
    (ht : PaStateIntegralStatement) : PaWitnessStatement :=
  paWitness_of_tests (paFiniteTest_of_marginal hm hl ht) ht paSideTop

end Parisi
