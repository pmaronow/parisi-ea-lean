module
public import Parisi.PinLikelihood.Statements.Factor
public import Parisi.PinLikelihood.Assembly.Scalar

public section
open MeasureTheory
open scoped Classical
namespace Parisi
open Spatial

theorem plNoiseFactor_of_transport (law : plNoiseLawStatement) (chg : plChangedStatement)
    (recon : plReconstructStatement) (nn : plVarianceNonnegStatement) (sc : plScalesStatement)
    (reg : plRegularStatement) (transfer : plTransferIntegralStatement)
    (transport : plTransportStatement) (outside : plOutsideStatement)
    (disj : plDisjointStatement) : plNoiseFactorStatement := by
  intro p d L B W f hw iw hm hb hf
  let μ := (iid (Features (Torus d L))).toMeasure
  have h := recon nn sc p d L B
  have hW (z) : W (plA p B z) = W z := hw.2 _ _ (h z).2
  have laws := law p d L B
  obtain ⟨_, hu, hn⟩ := reg p d L B
  have tr := transport _ μ _ _ hu hn (chg p d L B)
  have hwgt := (tr W hw.1 iw).1
  simp_rw [hW] at hwgt
  refine ⟨hwgt, ?_⟩
  have mr : Measurable (f ∘ plR p B) := hm.comp laws.2.1
  have br : ∀ᵐ z ∂μ, ‖(f ∘ plR p B) z‖ ≤ 1 :=
    ae_of_all _ fun z => by simpa only [Function.comp_apply, Real.norm_eq_abs] using hb (plR p B z)
  have ir : Integrable (f ∘ plR p B) μ := Integrable.of_bound mr.aestronglyMeasurable 1 br
  have pulled := (tr (fun z => W z * f (plR p B z)) (hw.1.mul mr)
    (iw.mul_bdd mr.aestronglyMeasurable br)).2
  have he := (transfer _ _ _ _ _ laws f hm ir).2
  have ind := disj plIid _ (incident B) W (f ∘ plR p B) hw.1 mr iw (fun _ => hb _) hw.2
    (fun z w eq => congrArg f (outside p d L B z w eq))
  have hr (z) : f (plR p B (plA p B z)) = f z := (congrArg f (h z).1).trans (hf z).symm
  simp_rw [hW, hr, ← mul_assoc] at pulled
  have hmean : (∫ z, (f ∘ plR p B) z ∂μ) = ∫ z, f z ∂μ :=
    he.symm.trans (integral_congr_ae (ae_of_all _ fun z => (hf z).symm))
  exact pulled.trans (ind.trans (congrArg (fun x => (∫ z, W z ∂μ) * x) hmean))

theorem plIntegrableFactor_of_noise (noise : plNoiseFactorStatement)
    (meas : plMeasurableGStatement) (pin : plPinnedInvariantStatement)
    (tree : plTreeTestStatement) (weight : plTreeWeightStatement) :
    plIntegrableFactorStatement := by
  intro p d L B i F W hm hb hw iw
  let H := F ∘ plG p B i
  have mh : Measurable H := hm.comp (meas p d L B i)
  have bh (ω) : |H ω| ≤ 1 := hb _
  obtain ⟨mf, bf, ef⟩ := tree d L H mh bh
  have inv (z) : plAverage H z = plAverage H (plT p B z) :=
    integral_congr_ae (ae_of_all _ fun τ => congrArg F (pin p d L B i z τ))
  obtain ⟨hi, he⟩ := noise p d L B W _ hw iw mf bf inv
  obtain ⟨hi', he'⟩ := weight d L H _ mh bh hi
  rw [ef] at he
  exact ⟨hi', he'.trans he⟩

theorem plFactor_of_integrable (fac : plIntegrableFactorStatement) : plFactorStatement := by
  intro p d L B i F W hm hb hw bw
  have iw : Integrable W (iid (Features (Torus d L))).toMeasure :=
    Integrable.of_bound hw.1.aestronglyMeasurable 1
      (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using bw z)
  exact (fac p d L B i F W hm hb hw iw).2

end Parisi
