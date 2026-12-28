module
public import Parisi.TaylorExpansion.Statements.Errors

namespace Parisi.TaylorExpansion.Proofs

open Parisi Parisi.Spatial

private theorem mean_neg_sub {V : Type} [Fintype V] (f g : V → ℝ) :
    Parisi.mean (fun x => -f x - g x) = -Parisi.mean f - Parisi.mean g := by
  simp only [Parisi.mean, Finset.sum_sub_distrib, Finset.sum_neg_distrib, sub_div, neg_div]

public theorem TayFreeError : Parisi.TayFreeErrorStatement := by
  intro p d L hs
  unfold Parisi.taySlots at hs
  have hint : Parisi.tayInteractionFirst d L := hs.2.2
  unfold Parisi.tayInteractionFirst at hint
  unfold Parisi.tayFreeError
  intro C i hodd N m n v R b s F P W hor hF hend hP
  have hend' := hend
  unfold Parisi.tayEndpoint at hend'
  have hodd' := hodd
  unfold Parisi.Spatial.oddTail at hodd'
  have hor' := hor
  unfold Parisi.Spatial.oriented at hor'
  obtain ⟨-, -, -, hs0, -, -, hOK, -⟩ := hor'

  have key : ∀ x y : Torus d L,
      taylorTail p i m (y + b) s (interaction N F x y) =
        -expect p i ∅ (fun σ => interaction N F x y σ * P.value σ y) -
          expect p i ∅ (fun σ => interaction N F x y σ - oneSwap b s y (interaction N F x y) σ) := by
    intro x y
    have hU := hend' i (y + b) s hs0 (interaction N F x y)
      (hint N (b + b + s) n v (2 * R) hOK F hF x y)
    rw [hU.1]
    have hfun : (fun σ => interaction N F x y σ * tayPoly W (y + b) s σ) =
        (fun σ => interaction N F x y σ * P.value σ y) := by
      funext σ
      rw [hP σ y]
    unfold tayStep oneSwap
    rw [hfun]

  have hmain : Parisi.mean (fun x => ∑ y, taylorTail p i m (y + b) s (interaction N F x y)) =
      Parisi.tayMain p i ∅ N F P - Parisi.Spatial.exchange p i ∅ N F b s := by
    unfold Parisi.tayMain Parisi.Spatial.exchange
    simp only [shiftPins, Finset.image_empty, key, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    exact mean_neg_sub _ _
  have habs := hodd' N m n v R b s hor F hF
  rw [hmain, abs_sub_comm] at habs
  exact habs

end Parisi.TaylorExpansion.Proofs
