module
public import Parisi.StarGeometry.Statements.Sampling

public section
open MeasureTheory
namespace Parisi
open Spatial

theorem sgExtra_of_parts (kernel : sgKernelIntegralStatement)
    (marks : sgMarksStatement) : sgExtraStatement := by
  intro d L a s
  exact kernel (Tree d L) (Leaves d) Prod.fst
    (fun τ α => Real.exp (twist a (leafField τ α) s)) measurable_fst (marks d L a s)

theorem sgSampling_of_parts (meas : sgExtraStatement) (energy : sgEnergyStatement)
    (boltz : sgGibbsMeasStatement) (pos : sgPinPositiveStatement)
    (condition : sgConditionStatement)
    (support : sgSupportStatement) : sgSamplingStatement := by
  intro rep p d L i B
  let a := amp d L i ∅
  let K := auxSpin p (torusK d L) a
  have hm := boltz _ _ K (fun s => energy p d L a s (meas d L a s))
  obtain ⟨hc, hP⟩ := condition _ _ K B hm (fun ω => pos _ _ K ω B)
  exact ⟨(rep.1 (Spin (Torus d L))).1.comp hc,
    fun ω => support d L B (K.conditionPlus B ω) (hP ω)⟩

theorem sgIntegrals_of_parts (kernel : sgKernelIntegralStatement) (sample : sgSamplingStatement)
    (finite : sgFiniteTestStatement) (bound : sgBoundedStatement) : sgIntegralsStatement := by
  intro rep p d L i B n F first
  obtain ⟨hm, M, hM⟩ := finite d L n F first
  have h := kernel _ _ (sgLaw p i B) (fun _ => F)
    (sample rep p d L i B).1 (hm.comp measurable_snd)
  let : IsProbabilityMeasure (ambient d L) := by
    unfold ambient treeLaw Cascade.markedLaw
    infer_instance
  obtain ⟨h₁, h₂⟩ := bound _ _ (ambient d L) (sgLaw p i B) F M hm hM h
  exact ⟨hm, h₁, h, h₂⟩

theorem sgSum_of_parts (sample : sgSamplingStatement) (integ : sgIntegralsStatement)
    (lin : sgLinearStatement) (tri : sgTriangleStatement) : sgSumStatement := by
  intro rep p d L B n r F I s c U A e first slots expansion mass he h
  have formula := fun i : System => lin p d L i B F I s c U
    (sample rep p d L i B).2 (integ rep p d L i B n F first)
    (fun t ht => integ rep p d L i B r (U t) (slots t ht)) expansion
  rw [formula .original, formula .auxiliary]
  exact tri I s c (fun t => expect p .original B (U t))
    (fun t => expect p .auxiliary B (U t)) A e mass he h

end Parisi
