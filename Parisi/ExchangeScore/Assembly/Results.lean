module
public import Parisi.ExchangeScore.Statements.Results

public section
namespace Parisi
open Spatial Contracts

theorem xsBaseMoment_of_move (hr : XsRowMoveStatement) : XsBaseMomentStatement := by
  intro aux p d L i m x s
  obtain ⟨hdist, first, hrow⟩ := hr d L x s m
  have h := (aux p d L).2.2.2.2.2.2.2 i ∅ 2 _ first (Equiv.addLeft x) hdist
  rw [Finset.image_empty] at h
  have eq : (fun σ : Config d L => |row s 0 1 (move σ x) 0| ^ (2*m)) =
      (fun σ => |row s 0 1 σ x| ^ (2*m)) := by
    funext σ
    rw [hrow σ]
  rw [← eq]
  exact h

theorem xsFacts_of_paths (hb : XsScoreBoundStatement) (hd : XsDerivativeStatement)
    (hc : XsCompareStatement) (he : XsEndpointStatement) (hz : XsStartStatement)
    (hg : XsDominationStatement) (ho : XsOrdersStatement) : XsFactsStatement := by
  intro aux heat spin rep profile p d L
  have A := aux p d L
  have K := profile p d L
  have small := hb d L K.1 (fun x => (K.2.2.1 x).1)
  have deriv := hd heat spin rep p d L K.1 A
  have cmp := hc rep p d L A
  constructor
  · intro i B x s hs
    have D := deriv i B x s hs
    refine ⟨?_, hg p d L i B x s (small x s hs) (cmp i B x s) D⟩
    intro n U hn hU
    have H := D n U hn hU
    exact ⟨H.1, H.2, hz p d L i B x s U, he spin rep p d L A i B x s n U hU⟩
  · intro i B x s hs
    exact ho p d L i B x s (small x s hs) (cmp i B x s) (deriv i B x s hs)

theorem xsResults_of_facts (hf : XsFactsStatement) (hm : XsBaseMomentStatement)
    (hb : XsCoeffStatement) : XsResultsStatement := ⟨hf, hm, hb⟩

theorem xsContract_of_facts (hf : XsFactsStatement)
    (aux : AuxKernelStatement) (heat : HeatStatement) (spin : SpinKernelStatement)
    (rep : ReplicasStatement) (profile : TorusProfileStatement) : ExchangeScoreStatement := by
  constructor
  · intro t _
    refine ⟨Real.exp (32 * t), Real.exp_pos _, ?_⟩
    intro p ht d L
    rw [← ht]
    exact (hf aux heat spin rep profile p d L).1
  · intro p d L n U hU
    exact (aux p d L).2.2.2.2.2.2.1 n U hU

end Parisi
