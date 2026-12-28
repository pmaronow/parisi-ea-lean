module
public import Parisi.Replicas.Statements.Mixture
import Mathlib.MeasureTheory.Function.LocallyIntegrable

public section
open MeasureTheory
namespace Parisi

theorem repPush_of_sampling (ker : RepKernelStatement) (cont : RepContinuousStatement) :
    RepPushStatement := by
  intro V _ Y _ _ _ f hf
  have hm := measurable_subtype_coe.comp (ker (Spin V))
  exact ⟨((Measure.measurable_map f hf.measurable).comp hm).subtype_mk,
    (ProbabilityMeasure.continuous_map hf).comp (cont V)⟩

theorem repConditional_of_push (win : RepWindowContinuousStatement)
    (push : RepPushStatement) : RepConditionalStatement := by
  intro V _ A
  exact push V Signed (fun σ => window A σ 0 1)
    ((continuous_apply 1).comp ((continuous_apply 0).comp (win V A)))

theorem repDraw_of_push (win : RepWindowContinuousStatement)
    (push : RepPushStatement) : RepDrawStatement := by
  intro V _ k A
  have hc : Continuous (repTuple A) := continuous_pi (fun i => win V (A i))
  exact ⟨hc.measurable, push V _ _ hc⟩

theorem repMass_of_draw (draw : RepDrawStatement) : RepMassStatement := by
  intro V _ k A P
  have hk := measurable_subtype_coe.comp (draw V k A).2.1
  exact isProbabilityMeasure_bind hk.aemeasurable
    (ae_of_all P.toMeasure fun G => (repDraw A G).property)

theorem repJoint_of_bind (draw : RepDrawStatement) (mass : RepMassStatement)
    (bindInt : RepBindStatement) (read : RepReadStatement) : RepJointStatement := by
  intro V _ k A P
  obtain ⟨hm, hk, hc⟩ := draw V k A
  have hp := mass V k A P
  refine ⟨hp, fun f => ?_⟩
  have hi : Integrable f (windowJoint A P) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (fun G => ∫ R, f R ∂(repDraw A G).toMeasure) = jointEvaluation A f :=
    funext fun G => (read V k A hm f G).2.2
  have hf := (ProbabilityMeasure.continuous_integral_continuousMap f).comp hc
  have ht := bindInt _ _ P (repDraw A) hk f f.continuous.measurable hi
  rw [he] at ht
  refine ⟨?_, ht.1, ht.2.1, hi, ht.2.2⟩
  rw [← he]
  exact hf

theorem repMixture_of_parts (ker : RepKernelStatement) (cont : RepContinuousStatement)
    (win : RepWindowContinuousStatement) (bindInt : RepBindStatement)
    (read : RepReadStatement) : RepMixtureStatement :=
  have push := repPush_of_sampling ker cont
  have draw := repDraw_of_push win push
  ⟨repConditional_of_push win push, repJoint_of_bind draw (repMass_of_draw draw) bindInt read⟩

end Parisi
