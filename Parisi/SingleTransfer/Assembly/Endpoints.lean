module
public import Parisi.SingleTransfer.Statements.Endpoints

public section
open MeasureTheory Set
namespace Parisi
open Spatial Parisi.ST

theorem StWeightMeas_of_atoms (hat : StAtomStatement) (hm : StAtomMeasStatement) :
    StWeightMeasStatement :=
  fun p d L ha s => hm p d L s ha (hat p d L s)

theorem StSampleEval_of_atoms (hat : StAtomStatement) (hfirst : StFirstLawStatement) :
    StSampleEvalStatement := by
  intro p d L i F hF _ _
  have hamp : amp d L i ∅ = fun _ => stScale i := by
    funext x
    cases i <;> simp [amp, stScale]
  unfold samples markedAverage
  rw [hamp]
  unfold avg
  apply integral_congr_ae
  filter_upwards with e
  rw [hfirst _ _ (hF e.1)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [hat p d L (stScale i) e σ]
  rfl

theorem StIdentify_of_path (hb : StBoundedPathStatement) (hl : StLeafSpinStatement) :
    StIdentifyStatement := by
  intro p d L ha hp s hs f hm hf
  have hm' : Measurable (fun w : W d L × Path d L × X d L => f w.1 w.2.2) :=
    hm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  obtain ⟨B, hB⟩ := hf
  exact (hb p hp s hs (fun w _ => f w) hm' ⟨B, fun w _ => hB w⟩).symm.trans
    (hl p ha s f hm ⟨B, hB⟩)

theorem StMarginal_of_identification (hw : StWeightStatement) (hn : StAvgNoiseStatement) :
    StMarginalStatement := by
  intro p d L hi s hs u hm hu
  obtain ⟨B, hB⟩ := hu
  exact (hi s hs (fun w _ => u w) (hm.comp measurable_fst) ⟨B, fun w _ => hB w⟩).trans
    (hn p s u hm ⟨B, hB⟩ fun e => (hw p s e).2)

end Parisi
