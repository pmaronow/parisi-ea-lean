module
public import Parisi.OddIteration.Statements.Envelope

public section
namespace Parisi
open Spatial Filter

theorem oiEnvelope_of_leaves (depth : oiVDepthStatement) (radiusBound : oiVRadiusStatement)
    (rounding : oiVRoundingStatement) (scaleBound : oiVScaleStatement)
    (word : oiVWordStatement) (site : oiVSiteStatement) (pins : oiVPinsStatement)
    (extend : oiVExtendStatement) : oiEnvelopeStatement := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n v R t hm ht
    obtain ⟨hr, hn, hv, hr'⟩ := depth m n v R t hm ht
    exact ⟨hr, hn, hv, (rounding m R _ hm (radiusBound m R t _ hm ht hr')).1⟩
  · refine (scaleBound (104^2) 60).mono ?_
    intro d hd m v t hm hv ht
    obtain ⟨hc, hw⟩ := word d m hd.1 hm
    exact site d m v _ hd.2 hc hw hv (depth m 0 v 0 t hm.1 ht).2.2.1
  · intro A hA
    refine (scaleBound A (2 * (A:ℝ)^2)).mono ?_
    intro d hd m b n v R h
    obtain ⟨_, hm, _, h20, _, hb⟩ := h.1
    obtain ⟨hmom, hsum⟩ := pins d A m b v hA hd.1 hd.2 hm h20 h.2.2.1 hb
    refine ⟨hmom, (le_add_of_nonneg_right (Nat.cast_nonneg b)).trans hsum, ?_⟩
    intro t ht
    obtain ⟨_, hn, hv, hr⟩ := depth m n v R t hm ht
    exact extend d A m b n v R t _ h hn hv
      ((rounding m R _ hm (radiusBound m R t _ hm ht hr)).2 A h.2.2.2)

end Parisi
