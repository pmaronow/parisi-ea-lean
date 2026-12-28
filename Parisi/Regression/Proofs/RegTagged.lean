module
public import Parisi.Regression.Statements.Sampling
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.MeasureTheory.Measure.GiryMonad

namespace Parisi.Regression.Proofs

open MeasureTheory ProbabilityTheory

private lemma tagged_map_measurable {X Y T : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace T] (ν : X → Measure T) (hν : Measurable ν)
    (hprob : ∀ x, IsProbabilityMeasure (ν x)) (g : X → Y) (hg : Measurable g) :
    Measurable (fun x => (ν x).map (Prod.mk (g x))) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  show Measurable (fun x => ((ν x).map (Prod.mk (g x))) s)
  let κ : Kernel X T := ⟨ν, hν⟩
  have : IsMarkovKernel κ := ⟨fun x => hprob x⟩
  have hm : Measurable (fun p : X × T => (g p.1, p.2)) :=
    (hg.comp measurable_fst).prodMk measurable_snd
  have ht : MeasurableSet ((fun p : X × T => (g p.1, p.2)) ⁻¹' s) := hs.preimage hm
  have key : Measurable fun x => κ x (Prod.mk x ⁻¹' ((fun p : X × T => (g p.1, p.2)) ⁻¹' s)) :=
    Kernel.measurable_kernel_prodMk_left ht
  have eq : ∀ x, ((ν x).map (Prod.mk (g x))) s =
      κ x (Prod.mk x ⁻¹' ((fun p : X × T => (g p.1, p.2)) ⁻¹' s)) := by
    intro x
    exact Measure.map_apply measurable_prodMk_left hs
  have h2 : (fun x => ((ν x).map (Prod.mk (g x))) s) =
      fun x => κ x (Prod.mk x ⁻¹' ((fun p : X × T => (g p.1, p.2)) ⁻¹' s)) :=
    funext eq
  rw [h2]
  exact key

public theorem RegTagged : Parisi.RegTaggedStatement := by
  unfold Parisi.RegTaggedStatement
  intro X Y V _ _ G g hG hg
  exact tagged_map_measurable (fun x => (replicas (G x)).toMeasure)
    (measurable_subtype_coe.comp hG) (fun x => (replicas (G x)).2) g hg

end Parisi.Regression.Proofs
