module
public import Parisi.SiteSwap.Statements.Sampling

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Spatial

theorem siteSwapRepresentation_of_cylinder_mixture (hf : siteSwapCylinderStatement)
    (hm : siteSwapMixtureStatement) : siteSwapRepresentationStatement := by
  intro hr p d L ha K
  let G := (auxSpin p K (amp d L .original ∅)).conditionPlus ∅
  have hg : Measurable G := (ha.2.2.2.2.2.1 K _ ∅).1
  have hk : Measurable (fun ω => replicas (G ω)) := (hr.1 _).1.comp hg
  have : IsProbabilityMeasure (ambient d L) := by
    unfold ambient treeLaw Cascade.markedLaw
    infer_instance
  obtain ⟨ν, hν⟩ := hm _ _ (ambient d L) _ hk
  refine ⟨ν, ?_⟩
  intro n F hF
  obtain ⟨hmeas, hint⟩ := hf d L n F hF
  exact ⟨hint ν, (hν F hmeas (hint ν)).2.2⟩

theorem siteSwapRowRelabel_of_pair_eval (he : siteSwapPairEvalStatement) :
    siteSwapRowRelabelStatement := by
  intro hr p d L K x s a b hab
  unfold markedAverage
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun ω => ?_
  let G := (auxSpin p K (amp d L .original ∅)).conditionPlus ∅ ω
  exact he hr _ G a b hab (fun v w =>
    siteSwapAbsRow x s 0 1 (fun i => if i = 0 then v else w))

theorem siteSwapSignedSlots_of_pair_score (hp : siteSwapPairSlotsStatement)
    (hs : siteSwapScoreSlotsStatement) : siteSwapSignedSlotsStatement := by
  intro d L x s F hF σ τ h
  have hS := hs d L x s 4 (fun a b ha hb => (hp d L x s 6 a b ha hb).2)
  exact congrArg₂ (· * ·) (hF σ τ (fun i hi => h i (Nat.lt_of_lt_of_le hi (by decide))))
    (hS σ τ h)

end Parisi
