module
public import Parisi.HilbertRepresentation.Statements.Sampling
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

public section
open MeasureTheory OverlapPaper
namespace Parisi

theorem hrLiftMaps : HrLiftStatement := by
  have hi : Measurable hrInclude := measurable_subtype_coe
  have hf : Measurable hrLift := measurable_probabilityPushMap hrInclude hi
  exact ⟨hi, hf, measurable_probabilityPushMap hrLift hf⟩

theorem hrJoint_of_lift (hl : HrLiftStatement) : HrJointStatement := by
  refine ⟨hl.2.1.prodMap (Measurable.of_eval fun i => hl.1.comp (measurable_pi_apply i)), ?_⟩
  intro Λ
  exact randomSamplingLaw_map Λ.toMeasure hrInclude hl.1

theorem hrGramMap : HrGramMapStatement := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  unfold hrGram
  split_ifs
  · exact measurable_const
  · exact (measurable_pi_apply i).inner (measurable_pi_apply j)

theorem hrKernel_of_gramMap (ha : HrGramMapStatement) : HrKernelStatement := by
  intro hrep
  have hk : Measurable (fun G : Law Hilbert => (replicas G).toMeasure) :=
    measurable_subtype_coe.comp hrep
  exact (Measure.measurable_map hrGram ha).comp hk

theorem hrTransport_of_joint (hj : HrJointStatement) (ha : HrGramMapStatement) :
    HrTransportStatement := by
  have hm : Measurable (fun p : Law Hilbert × (ℕ → Hilbert) => hrGram p.2) :=
    Measurable.comp ha measurable_snd
  refine ⟨hm.comp hj.1, ?_⟩
  intro Λ
  rw [← hj.2 Λ, Measure.map_map hm hj.1]
  rfl

theorem hrSampling_of_transport (hl : HrLiftStatement) (ha : HrGramMapStatement)
    (hk : HrKernelStatement) (hs : HrSupportStatement) (hb : HrBindStatement)
    (ht : HrTransportStatement) : HrSamplingStatement := by
  intro hrep
  have hm := hk hrep
  refine ⟨hl.2.2, hm, ht.1, fun Λ => ⟨hs hl.1 hl.2.1 Λ, ?_⟩⟩
  exact (hb ha hm (hrDirecting Λ)).trans (ht.2 Λ)

theorem hrSampling_of_leaves (hs : HrSupportStatement) (hb : HrBindStatement) :
    HrSamplingStatement :=
  hrSampling_of_transport hrLiftMaps hrGramMap (hrKernel_of_gramMap hrGramMap) hs hb
    (hrTransport_of_joint (hrJoint_of_lift hrLiftMaps) hrGramMap)

end Parisi
