module
public import Parisi.AuxKernel.Statements.Forest

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
namespace Parisi
open Cascade Spatial Contracts

theorem akForestSplit_of_reindex (hr : AKRootStatement) (hs : AKSlotStatement)
    (hp : AKReindexStatement) (hc : AKCurryStatement) : AKForestSplitStatement := by
  intro r m
  have hk : MeasurePreserving akChildren (akTailLaw (Fin.tail m)).toMeasure
      (akChildrenLaw (Fin.tail m)) :=
    (hc r (Fin.tail m)).comp (hp r (Fin.tail m) (hs r))
  exact ((MeasurePreserving.id _).prod hk).comp (hr r m)

theorem akRealizeLaw_of_weights (hw : PoissonWeightsStatement)
    (hd : AKGridStatement) : AKRealizeLawStatement := by
  intro d L
  have hm := (hw _ (exponent d) (hd d).2.2.1).1
  have h : MeasurePreserving (weights (exponent d)) (forestLaw (exponent d)).toMeasure
      (weightLaw (exponent d)).toMeasure := ⟨hm, rfl⟩
  exact h.prod (MeasurePreserving.id (akMarksLaw d L).toMeasure)

theorem akGood_of_raw (hr : AKRealizeLawStatement) (hm : AKExtraMeasStatement)
    (hg : AKRawGoodStatement) : AKGoodStatement := by
  intro d L a
  apply ae_all_iff.mpr
  intro σ
  have hpos : ∀ᵐ τ ∂treeLaw d L, 0 < extra a τ σ := by
    rw [← (hr d L).map_eq, ae_map_iff (hr d L).measurable.aemeasurable
      (measurableSet_lt measurable_const (hm d L a σ))]
    filter_upwards [hg d L a] with p hp
    exact integral_exp_pos (hp σ)
  filter_upwards [hpos] with τ hτ
  exact ⟨Integrable.of_integral_ne_zero hτ.ne', hτ⟩

end Parisi
