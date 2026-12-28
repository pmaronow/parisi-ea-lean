module
public import Parisi.ColumnSwap.Statements.Exchange

namespace Parisi.ColumnSwap.Proofs

open Parisi Parisi.Spatial Parisi.ColumnSwap

public theorem csChangeSlots : Parisi.csChangeSlotsStatement := by
  unfold Parisi.csChangeSlotsStatement
  intro hForm hMat d L N r b s n v R hOK F hF
  unfold Parisi.csFirstMatrixStatement at hMat

  have hOK' := hOK
  unfold Parisi.Spatial.Node.OK at hOK'
  obtain ⟨hch, hsmall, -, -⟩ := hOK'
  have hValid : N.input.Valid n R := hsmall.1

  have hF' : ∀ (z : Parisi.Torus d L) (σ τ : Parisi.Spatial.Config d L),
      (∀ i : ℕ, i < n → σ i = τ i) → F σ z = F τ z := hF
  have hIn : ∀ (z : Parisi.Torus d L) (σ τ : Parisi.Spatial.Config d L),
      (∀ i : ℕ, i < n → σ i = τ i) → N.input.value σ z = N.input.value τ z :=
    (hForm n R N.input hValid).2.2
  constructor
  ·
    unfold Parisi.Spatial.FieldFirst Parisi.Spatial.First
    intro x σ τ h
    show testChange N F b s σ x = testChange N F b s τ x

    have hturn : ∀ y : Parisi.Torus d L, ∀ i : ℕ, i < n →
        turn b s y σ i = turn b s y τ i := by
      intro y i hi
      simp only [Parisi.ColumnSwap.turn, h i hi]

    have hcol : ∀ z y : Parisi.Torus d L,
        column N.chain b s σ z y = column N.chain b s τ z y := by
      intro z y
      exact congrFun (congrFun (hMat hForm N.chain r n R hch _ _ (hturn y)) z) y
    have hdel : deltaMat F b s σ (column N.chain b s σ) =
        deltaMat F b s τ (column N.chain b s τ) := by
      funext z y
      show (F σ z - F (turn b s y σ) z) * column N.chain b s σ z y =
        (F τ z - F (turn b s y τ) z) * column N.chain b s τ z y
      rw [hF' z σ τ h, hF' z (turn b s y σ) (turn b s y τ) (hturn y), hcol z y]
    have hin : N.input.value σ = N.input.value τ := by
      funext z
      exact hIn z σ τ h
    show act (deltaMat F b s σ (column N.chain b s σ)) (N.input.value σ) x =
      act (deltaMat F b s τ (column N.chain b s τ)) (N.input.value τ) x
    rw [hdel, hin]
  ·
    unfold Parisi.Spatial.FieldFirst Parisi.Spatial.First
    intro x σ τ h
    show Real.sqrt (∑ y, (F σ x - swapTest y (y+s) (fun τ' => F τ' x) σ)^2) =
      Real.sqrt (∑ y, (F τ x - swapTest y (y+s) (fun τ' => F τ' x) τ)^2)
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    have e1 : F σ x = F τ x := hF' x σ τ h
    have e2 : swapTest y (y+s) (fun τ' => F τ' x) σ =
        swapTest y (y+s) (fun τ' => F τ' x) τ := by
      show F (fun i => σ i ∘ Equiv.swap y (y+s)) x = F (fun i => τ i ∘ Equiv.swap y (y+s)) x
      exact hF' x _ _ (fun i hi => by simp only [h i hi])
    rw [e1, e2]

end Parisi.ColumnSwap.Proofs
