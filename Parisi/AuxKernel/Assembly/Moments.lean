module
public import Parisi.AuxKernel.Statements.Moments

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
namespace Parisi
open Cascade Spatial Contracts

theorem akReferenceLaw_of_product (hs : SpinKernelStatement) (ha : AKPinnedAtomStatement)
    (hr : AKReferenceStatement) (hg : AKFixedGoodStatement)
    (he : AKProductExpStatement) : AKReferenceLawStatement := by
  intro p d L K a w B
  obtain ⟨hm,h⟩ := hr d L B (ha hs _ (fun _ => 0) B)
  refine ⟨hm, fun z => (h _).1, ?_⟩
  have hz : ∀ᵐ z ∂akGaussLaw d L, AKLeafGood a (w,z.2) :=
    Measure.quasiMeasurePreserving_snd.ae (hg d L a w)
  filter_upwards [hz] with z hgood
  rw [(he p d L K a w (akRef B) z hgood).2]
  exact (h _).2

theorem akZGood_of_joint (hj : AKJointLawStatement) (hg : AKFixedGoodStatement)
    (he : AKProductExpStatement) : AKZGoodStatement := by
  intro p d L K a w ν
  refine ⟨(hj p d L K a w).1.exp.stronglyMeasurable.integral_prod_right'.measurable, ?_⟩
  have hz : ∀ᵐ z ∂akGaussLaw d L, AKLeafGood a (w,z.2) :=
    Measure.quasiMeasurePreserving_snd.ae (hg d L a w)
  filter_upwards [hz] with z hgood
  have hi := (he p d L K a w ν z hgood).1
  exact ⟨hi, integral_exp_pos hi⟩

theorem akPinMoments_of_real (hd : AKGridStatement) (hv : AKVarianceCapStatement)
    (hr : AKReferenceLawStatement) (hz : AKZGoodStatement)
    (hs : AKRescaleStatement) (hm : AKRealMomentsStatement) : AKPinMomentsStatement := by
  intro p d L K A q B a ha V C
  have hb (w : Law (Leaves d)) :
      AKBoundedMoment (akGaussLaw d L) (akPinZ p K a w B) q C := by
    obtain ⟨hcard, _, he⟩ := hr p d L K a w B
    exact hs _ _ (akZ p K a w (akRef B)) _ _ _ _ (Nat.cast_pos.mpr hcard)
      ((hz p d L K a w (akRef B)).2.mono fun _ hh => hh.2) he
      (hm p d L K a V (hv p d L (hd d).2.1 K a A ha) q w (akRef B))
  exact fun w => ⟨hb w, fun n => hb (akCut w n)⟩

end Parisi
