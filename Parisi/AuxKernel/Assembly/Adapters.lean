module
public import Parisi.AuxKernel.Statements.Adapters

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
namespace Parisi
open Cascade Spatial Contracts

open OAI.IsingPerceptron

theorem akCoupling_of_repacking (hd : AKGridStatement) (hp : AKPackLawStatement)
    (hw : AKWeightsMapStatement) (hv : AKVertexStatement) (hm : AKSendStatement)
    (hl : AKStepLawStatement) (hs : AKPathSumStatement) : AKCouplingStatement := by
  intro d L a
  obtain ⟨e,he⟩ := hv (depth d)
  have hp' := hp _ (exponent d) (akB d) (fun _ => rfl)
  have hm' := hm d L a (hl d L a).1 e
  refine ⟨Prod.map (akPack (depth d)) (akSend a e), hp'.prod hm', ?_⟩
  have ht : ∀ᵐ q ∂akRaw d L, MeasurePreserving (akTag (depth d)) (akRealize q).1.toMeasure
      (labeledLeafLaw (depth d) (akPack (depth d) q.1)) :=
    Measure.quasiMeasurePreserving_fst.ae (hw _ _ (hd d).2.2.1)
  filter_upwards [ht] with q hq
  refine ⟨hq, fun σ α => ?_⟩
  rw [hs d L a, cascadeCoordinateEnergy, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [← he α i]
  exact congrArg (fun v : AKChildIndex (depth d) => akStep a (q.2 v.1 v.2) σ)
    (e.symm_apply_apply ⟨i, child α i⟩).symm

theorem akRawGood_of_coordinates (hd : AKGridStatement) (hl : AKStepLawStatement)
    (he : AKEnvelopeStatement) (hc : AKCouplingStatement)
    (hi : AKCoordinateStatement) : AKRawGoodStatement := by
  intro d L a
  obtain ⟨hm,hg⟩ := hl d L a
  exact hi d L a (hd d).2.2.1 hm (he d L a hm hg) (hc d L a)

theorem akRealMoments_of_integer (hj : AKJointLawStatement) (hz : AKZGoodStatement)
    (hi : AKIntegerStatement) (hr : AKRoundStatement)
    (hl : AKLiftStatement) : AKRealMomentsStatement := by
  intro p d L K a V hv q w ν
  obtain ⟨hm,hg⟩ := hj p d L K a w
  obtain ⟨hmeas,hpos⟩ := hz p d L K a w ν
  have : IsProbabilityMeasure (akGaussLaw d L) := by
    unfold akGaussLaw
    infer_instance
  obtain ⟨h1,h2,h3,h4⟩ := hi _ _ (akGaussLaw d L) (ν.toMeasure.prod w.toMeasure).toProbabilityMeasure
    (akH p K a w) (akVar p K a) V hm hg hv ⌈|q|⌉₊
  exact hl _ _ _ q V hmeas (hpos.mono fun _ h => h.2) (fun x => hr x q) h1 h2 h3 h4

theorem akExtraMoments_of_integer (ht : AKTwistLawStatement) (hf : AKFixedGoodStatement)
    (hm : AKExtraMeasStatement) (hi : AKIntegerStatement) (hr : AKRoundStatement)
    (hl : AKLiftStatement) : AKExtraMomentsStatement := by
  intro d L a V hv q w σ
  let H := fun p : AKMarks d L × Leaves d => twist a (leafField (w,p.1) p.2) σ
  have hg := ht d L a σ w
  have hH : Measurable H := measurable_from_prod_countable_left fun α => (hg α).measurable
  obtain ⟨h1,h2,h3,h4⟩ := hi _ _ (akMarksLaw d L).toMeasure w H (akV a).toNNReal V
    hH hg hv ⌈|q|⌉₊
  exact hl _ _ (fun z => extra a (w,z) σ) q V
    ((hm d L a σ).comp (measurable_const.prodMk measurable_id))
    ((hf d L a w).mono fun _ h => (h σ).2) (fun x => hr x q) h1 h2 h3 h4

end Parisi
