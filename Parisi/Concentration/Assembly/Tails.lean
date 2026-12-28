module
public import Parisi.Concentration.Statements.Tails

@[expose] public section
namespace Parisi
open Local

theorem concMGFLimit_of_fatou (hm : ConcMeanLimitStatement) (hf : ConcFatouStatement) :
    ConcMGFLimitStatement := by
  intro n Q f Z L hi hc hb hz hmgf a ha
  have hmean := hm n Q f Z hi hc hb hz
  refine hf _ Q (fun k => concTilt a (concCenter Q (Z k))) (concTilt a (concCenter Q f))
    _ (Real.exp_pos _).le (fun _ _ => (Real.exp_pos _).le) (fun k => hmgf k a ha) ?_
  intro x
  exact (((hz x).sub hmean).const_mul a).rexp

theorem concFinMGF_of_approximation (hs : ConcSmoothMGFStatement)
    (ha : ConcApproximationStatement) (hl : ConcMGFLimitStatement) : ConcFinMGFStatement := by
  intro n Q V hV f L hL h hi
  obtain ⟨Z, hz, hb, ht⟩ := ha n f L hL h
  exact hl n Q f Z L hi (fun k => (hz k).1.continuous) hb ht
    (fun k => hs n Q V hV (Z k) L hL (hz k).2.2 (hz k).1 (hz k).2.1)

theorem concFinTail_of_mgf (hm : ConcFinMGFStatement) (hc : ConcChernoffStatement)
    (hb : ConcBothStatement) : ConcFinTailStatement := by
  intro n Q V hV f L hL h hi
  have hn : lip L (fun x => -f x) := by
    intro x y
    rw [neg_sub_neg, sub_sq_comm]
    exact h x y
  exact hb n Q f L hi (hc n Q f L hL hi (hm n Q V hV f L hL h hi))
    (hc n Q _ L hL hi.neg (hm n Q V hV _ L hL hn hi.neg))

theorem concFinTail_of_limits (hs : ConcSmoothMGFStatement) (ha : ConcApproximationStatement)
    (hm : ConcMeanLimitStatement) (hf : ConcFatouStatement) (hc : ConcChernoffStatement)
    (hb : ConcBothStatement) : ConcFinTailStatement :=
  concFinTail_of_mgf (concFinMGF_of_approximation hs ha (concMGFLimit_of_fatou hm hf)) hc hb

end Parisi
