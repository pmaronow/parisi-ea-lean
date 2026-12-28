module
public import Parisi.AuxKernel.Statements.Cuts

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
namespace Parisi
open Cascade Spatial Contracts

theorem akCutLaw_of_boxes (hb : AKBoxesStatement) (hm : AKCutMeasStatement)
    (hs : AKCutSupportStatement) (hp : AKCutMassStatement)
    (hi : AKCutIntegralStatement) : AKCutLawStatement := by
  intro r w
  obtain ⟨hmono, hu, hfin⟩ := hb r
  obtain ⟨ht, hne⟩ := hp r w hmono hu
  exact ⟨ht, fun n => ⟨hm r n, _, (hfin n).insert _, hs r n w⟩, hi r w hmono hu ht hne⟩

theorem akCutSpin_of_integrals (hs : SpinKernelStatement) (ha : AKPinnedAtomStatement)
    (hc : AKCutLawStatement) (hl : AKAtomLimitStatement) : AKCutSpinStatement := by
  intro p d L K a B ω hω
  let H := (auxSpin p K a).hamiltonian
  refine hl _ B (H ω) (fun n => H (ω.1, akCut ω.2.1 n, ω.2.2)) ?_
    (fun A => ha hs _ A B)
  intro σ
  have ht := (hc _ ω.2.1).2.2 _ (hω σ).1
  exact tendsto_const_nhds.add ((Real.continuousAt_log (hω σ).2.ne').tendsto.comp ht)

theorem akFixedGood_of_mean (hm : AKLeafAverageStatement) : AKFixedGoodStatement := by
  intro d L a w
  apply ae_all_iff.mpr
  intro σ
  filter_upwards [(hm d L a w σ).1] with z hz
  exact ⟨hz, integral_exp_pos hz⟩

theorem akScaleIdentity : AKScaleIdentityStatement := by
  intro d L a y t σ
  unfold twist
  rw [Finset.mul_sum]
  simp only [mul_assoc]

theorem akScaleDeriv_of_fixed (hg : AKFixedGoodStatement)
    (hi : AKScaleIdentityStatement) (hw : AKExpWindowStatement) (he : AKApplyWindowStatement) : AKScaleDerivStatement := by
  intro d L a w t
  filter_upwards [hg d L (fun x => (t+2) * a x) w, hg d L (fun x => (t-2) * a x) w]
    with z hp hn
  intro σ F C hC hF
  apply he hw _ w (fun α => twist a (leafField (w,z) α) σ) F C t hC hF
  · simpa only [hi d L a] using (hp σ).1
  · simpa only [hi d L a] using (hn σ).1

end Parisi
