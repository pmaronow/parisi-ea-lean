module
public import Parisi.ExchangeScore.Statements.Tree

public section
open MeasureTheory
namespace Parisi
open Spatial

theorem xsMix_of_fubini (hnice : XsNiceStatement) (hprob : XsMeasureStatement)
    (hs : XsSampleStatement) (hline : XsProfileLineStatement)
    (hf : XsFubiniStatement) : XsMixStatement := by
  intro rep p d L aux i B x s n U hU
  have good := hnice d L n U hU
  exact hf d L (hprob d L).1 p i B x s U good
    (fun θ => hs rep p d L aux (hprob d L).2 (swappedProfile x s θ) i B U good)
    (hline d L p x s)

theorem xsTreeCalculus_of_slopes (hc : XsRateContinuityStatement)
    (hb : XsSlopeBoundStatement) (hd : XsSlopeIntegralStatement) : XsTreeCalculusStatement := by
  intro d L hp F G M hF hG bound close
  exact ⟨hc d L hp G M hG bound (fun τ => (close τ).1),
    hd d L hp F G M hF hG (hb d L F G M close bound) close⟩

theorem xsDerivative_of_conditional (hm : XsMixStatement) (hprob : XsMeasureStatement)
    (hc : XsConditionalStatement) (ht : XsTreeCalculusStatement)
    (hslot : XsScoreSlotsStatement) : XsDerivativeStatement := by
  intro heat spin rep p d L hK aux i B x s hs n U _ hU
  let V : Test d L := fun σ => U σ * score n x s σ
  have F := hm rep p d L aux i B x s n U hU
  have H := hm rep p d L aux i B x s (n+2) V (hslot d L x s n U hU)
  obtain ⟨M, _, hM⟩ := H.2.1
  let G := fun τ θ => p.t * xsPathF p i B x s V τ θ
  have hG : xsTreeInt d L G := fun θ => (H.1 θ).const_mul p.t
  have bound : ∀ τ θ, |G τ θ| ≤ |p.t| * M := by
    intro τ θ
    exact (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hM τ θ) (abs_nonneg _))
  have D := ht d L (hprob d L).1 _ G (|p.t| * M) F.1 hG bound
    (fun τ => hc heat spin rep d L hK p x s hs B (xsOffset i τ) n U hU)
  have eq : xsTreeMean G = fun θ => p.t * along p i B x s V θ := by
    funext θ
    rw [H.2.2]
    exact integral_const_mul p.t _
  rw [eq] at D
  rw [F.2.2]
  exact D

end Parisi
