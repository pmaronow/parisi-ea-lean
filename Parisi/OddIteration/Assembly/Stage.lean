module
public import Parisi.OddIteration.Statements.Stage

public section
namespace Parisi
open Spatial Filter

theorem oiSupply_of_envelope (he : oiEnvelopeStatement) : oiSupplyStatement := by
  have free : ∀ᶠ d : Dim in atTop, ∀ (L : Side) (x : OiData d L), 0 < x.C →
      momentRange d x.m → 1 ≤ x.n → 1 ≤ x.v → radius x.r ≤ x.R →
      (x.v:ℝ) ≤ Real.rpow d.val (1/8:ℝ) → oiReady x := by
    refine he.2.1.mono ?_
    intro d hd L x hc hm hn hv hr hsmall
    refine ⟨hc, hm, hn, hv, hr, ?_⟩
    intro t ht
    obtain ⟨a,b,c,e⟩ := he.1 x.m x.n x.v x.R t hm.1 ht
    exact ⟨a,b,c,e,hd x.m x.v t hm hsmall ht⟩
  refine ⟨free, ?_⟩
  intro A hA
  refine (free.and (he.2.2 A hA)).mono ?_
  intro d hd L x b hc hx hr
  obtain ⟨hm,hv,hreg⟩ := hd.2 x.m b x.n x.v x.R hx
  exact ⟨hd.1 L x hc hm hx.1.2.2.1 hx.2.1 hr hv, hreg⟩

theorem oiAdvance_of_children (hc : oiCostsStatement) (ch : oiChildrenStatement)
    (left : oiLeftNextStatement) : oiAdvanceStatement := by
  intro d L x t N E b ready ht hN hE
  obtain ⟨_, hn, hv, _, _⟩ := ready.2.2.2.2.2 t ht
  have cost := (hc.1 x.C x.m x.n x.v b ready.1 ready.2.1.1).2 _ _ hn hv
  refine ⟨hc.2.1 d L _ _ E N _ _ _ _ _ hE cost.1, ?_, ?_⟩
  · intro a ha
    have h := ch d L x t N E 0 hE (by rw [zero_add]; exact hN.1.2.2.2) a ha
    exact ⟨h.1, h.2.1⟩
  · intro F hF hs a ha
    have h := ch d L x t N E F.width hE hF.2.2.1 a ha
    exact ⟨h.1,h.2.1,left d L x t F hF.2.1,h.2.2,hs a ha⟩

theorem oiStage_of_parts (he : oiEnvelopeStatement) (hc : oiCostsStatement)
    (step : oiEligibleStatement) (ch : oiChildrenStatement) (left : oiLeftNextStatement) :
    oiStageStatement :=
  ⟨oiSupply_of_envelope he, step, oiAdvance_of_children hc ch left⟩

end Parisi
