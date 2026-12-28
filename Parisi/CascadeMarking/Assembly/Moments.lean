module
public import Parisi.CascadeMarking.Statements.Moments

@[expose] public section
noncomputable section
open MeasureTheory Parisi.Cascade
namespace Parisi.CascadeMarking

theorem singleSign_of_sections (path : PathLawStatement) (env : EnvelopeStatement)
    (sections : MassSectionStatement) (tonelli : TonelliStatement) : SingleSignStatement := by
  intro r m T _ ν X h
  obtain ⟨hm, hs⟩ := sections r T X h.1
  have hf := tonelli r T (weightLaw m) ν X h.1 hm (path r T ν) (env r T ν X h)
  have he : (fun p : Law (Branches r) × Marks r T => markedSum X p.1 p.2) =
      fun p => (mass X p).toReal := funext fun p => (hs p).1
  refine ⟨he.symm ▸ hm.ennreal_toReal, ?_, ?_⟩
  · exact (ae_lt_top hm hf).mono fun p hp => (hs p).2 hp
  · rw [he]
    exact integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf

theorem moments_of_singleSign (single : SingleSignStatement) (recip : InverseStatement) :
    MomentsStatement := by
  intro r m T _ ν X h
  obtain ⟨hm, hg, hi⟩ := single r m T ν X h
  have hn : MarkEnvelope ν (-X) := by
    obtain ⟨hx, A, g, h1, h2⟩ := h
    exact ⟨hx.neg, A, g, h1, fun y => by simpa only [Pi.neg_apply, abs_neg] using h2 y⟩
  obtain ⟨_, hg', hi'⟩ := single r m T ν (-X) hn
  refine ⟨hm, hg, hi, hi'.mono' hm.inv.aestronglyMeasurable ?_⟩
  filter_upwards [hg, hg'] with p hp hp'
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp.2)]
  exact recip r T X p hp hp'

end Parisi.CascadeMarking
